(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   The model of files ([Model/File.v]) with the events on folders and paths of
   [Effect/Dir.v], [Effect/Path.v] and [Effect/TempFile.v].  [Model/DirSpec.v] has the rules
   to prove programs correct with.

   Luck orders a folder that is listed, and names what is temporary.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List PString.
From Crane Require Import Monad.ITree Effect.Dir Effect.Path Effect.TempFile.
From Crane Require Export Model.File.
Import ListNotations.
Local Abbreviation length := List.length.

(** * Luck *)

(** [w] after [luck] was asked [n] times. *)
Definition next_luck (n : nat) (w : world) : world :=
  {| names := names w; files := files w; handles := handles w;
     place := {| folders := folders (place w); current := current (place w); temporary := temporary (place w);
                 luck := fun k => luck (place w) (n + k) |} |}.

(** [l] in the order that [luck] gives. *)
Fixpoint arrange {A} (luck : nat -> nat) (l : list A) : list A :=
  match l with
  | [] => []
  | x :: l =>
    let l' := arrange (fun k => luck (S k)) l in
    let n := Nat.modulo (luck 0) (S (length l')) in
    firstn n l' ++ x :: skipn n l'
  end.

(** * Folders *)

Definition add_folder (p : location) (w : world) : world := set_folders (p :: folders (place w)) w.

(** Make the folders that the names [l] lead through from [here], a folder,
    that are not there; [fresh] once one was made.  No answer for [.] and [..]
    after that, which systems take differently. *)
Fixpoint make_folders (l : list bytes) (here : location) (fresh : bool) (w : world) : option (world * bool) :=
  match l with
  | [] => Some (w, true)
  | n :: l =>
    match step_of n with
    | Into n =>
      let p := n :: here in
      if is_folder w p then make_folders l p fresh w
      else match lookup_name p (names w) with
           | Some _ => Some (w, false)
           | None => make_folders l p true (add_folder p w)
           end
    | Stay => if fresh then None else make_folders l here fresh w
    | Up => if fresh then None else make_folders l (tl here) fresh w
    end
  end.

(** [w] without the file or folder at [p], or anything in it. *)
Definition remove_all (p : location) (w : world) : world :=
  set_folders (filter (fun q => negb (within p q)) (folders (place w)))
    (set_names (filter (fun qi => negb (within p (fst qi))) (names w)) w).

(** * Paths as they are written *)

Fixpoint joined (l : list bytes) : bytes :=
  match l with
  | [] => []
  | [n] => n
  | n :: l => n ++ 47%uint63 :: joined l
  end.
(** The absolute path to [p]. *)
Definition written (p : location) : bytes := 47%uint63 :: joined (rev p).

(** The names from one location, outermost first, to another. *)
Fixpoint between (from to_ : list bytes) : list bytes :=
  match from, to_ with
  | a :: from', b :: to' =>
    if same_bytes a b then between from' to' else map (fun _ => [46; 46]%uint63) from ++ to_
  | _, _ => map (fun _ => [46; 46]%uint63) from ++ to_
  end.
Definition relative_to (from to_ : location) : bytes :=
  match between (rev from) (rev to_) with [] => [46%uint63] | l => joined l end.

(** * Temporary files *)

(** [n] in decimal, its last [fuel] digits. *)
Fixpoint digits (fuel n : nat) : bytes :=
  match fuel with
  | O => []
  | S fuel => (if Nat.ltb n 10 then [] else digits fuel (Nat.div n 10)) ++ [PrimInt63.add 48 (int_of (Nat.modulo n 10))]
  end.

(** A name none of [taken] is: that number after [prefix], or if it is taken
    one that is longer than all. *)
Definition unused (number : nat) (taken : list bytes) (prefix : bytes) : bytes :=
  let n := prefix ++ digits 20 number in
  if existsb (same_bytes n) taken then prefix ++ repeat 48%uint63 (S (list_max (map (@length int) taken))) else n.

(** What a name made for [prefix] starts with: its last name. *)
Definition kept_prefix (prefix : string) : bytes :=
  let n := last (split_path (to_list prefix)) [] in
  match step_of n with Into n => n | _ => [116; 109; 112]%uint63 (* tmp *) end.

(** [name] in the folder written [folder]. *)
Definition entry (folder name : bytes) : bytes :=
  match folder with
  | [] => name
  | _ => if PrimInt63.eqb (last folder 0%uint63) 47 then folder ++ name else folder ++ 47%uint63 :: name
  end.

(** A new folder for [prefix]: where it is and its path. *)
Definition new_temporary (prefix : string) (w : world) : option (world * (location * bytes)) :=
  match locate w (temporary (place w)) with
  | Some base =>
    if is_folder w base then
      let n := unused (luck (place w) 0) (children w base) (kept_prefix prefix) in
      Some (add_folder (n :: base) (next_luck 1 w), (n :: base, entry (to_list (temporary (place w))) n))
    else None
  | None => None
  end.

(** * Events *)

(** The events of [Effect/Dir.v]. *)
Definition perform_dirE {T} (e : dirE T) (w : world) : option (world * T) :=
  match e in dirE T return option (world * T) with
  | CreateDirectory path =>
    match to_list path with
    | [] => Some (w, false)
    | c =>
      let start := start_of (place w) c in
      if is_folder w start then make_folders (split_path c) start false w else None
    end
  | RemoveDirectory path =>
    if (ends_with_name path && keeps_current w path)%bool then
      match locate w path with
      | Some p => Some (remove_all p w, true)
      | None => None
      end
    else None
  | ListDirectory path =>
    match locate w path with
    | Some p =>
      if is_folder w p
      then let l := children w p in
           Some (next_luck (length l) w, map of_list (firstn (nat_of 65536) (arrange (luck (place w)) l)))
      else Some (w, [])
    | None => Some (w, [])
    end
  | CurrentPath => Some (w, of_list (written (current (place w))))
  | TryListDirectory path =>
    match locate w path with
    | Some p =>
      if is_folder w p
      then let l := children w p in
           Some (next_luck (length l) w,
                 if Nat.leb (length l) (nat_of 65536) then Some (map of_list (arrange (luck (place w)) l)) else None)
      else Some (w, None)
    | None => Some (w, None)
    end
  | TryCurrentPath => Some (w, Some (of_list (written (current (place w)))))
  end.
#[export] Instance dirE_model : Modelled world dirE := @perform_dirE.

(** Whether something is at [p]. *)
Definition is_there (w : world) (p : location) : bool :=
  is_folder w p || match lookup_name p (names w) with Some _ => true | None => false end.

(** The canonical form of [path], [Some None] where there is none, and [None]
    where systems differ. *)
Definition canonical_in (w : world) (path : string) : option (option string) :=
  match to_list path with
  | [] => None (* the current folder, or an error *)
  | c =>
    match locate w path with
    | Some p => Some (if is_there w p then Some (of_list (written p)) else None)
    | None =>
      (* some systems go on from a file by [.] and [..] *)
      if forallb (fun n => match step_of n with Into _ => true | _ => false end) (split_path c)
      then Some None else None
    end
  end.
Definition relative_in (w : world) (path : string) : option string :=
  option_map (fun p => of_list (relative_to (current (place w)) p)) (locate w path).
Definition absolute_in (w : world) (path : string) : option string :=
  match to_list path with
  | [] => None
  | (b :: _) as c => Some (if PrimInt63.eqb b 47 then path else of_list (entry (written (current (place w))) c))
  end.

(** The events of [Effect/Path.v]. *)
Definition perform_pathE {T} (e : pathE T) (w : world) : option (world * T) :=
  match e in pathE T return option (world * T) with
  | Canonical path =>
    option_map (fun s => (w, match s with Some s => s | None => ""%pstring end)) (canonical_in w path)
  | Relative path => option_map (pair w) (relative_in w path)
  | Absolute path => option_map (pair w) (absolute_in w path)
  | TryCanonical path => option_map (pair w) (canonical_in w path)
  | TryRelative path => option_map (fun s => (w, Some s)) (relative_in w path)
  | TryAbsolute path => option_map (fun s => (w, Some s)) (absolute_in w path)
  | IsDirectory path => Some (w, folder_at w path)
  | IsRegularFile path => Some (w, match file_at w path with Some _ => true | None => false end)
  end.
#[export] Instance pathE_model : Modelled world pathE := @perform_pathE.

(** What makes a temporary folder, or a file in one, and its path. *)
Definition temporary_folder (prefix : string) (w : world) : option (world * string) :=
  option_map (fun r => (fst r, of_list (snd (snd r)))) (new_temporary prefix w).
Definition temporary_file (prefix : string) (w : world) : option (world * string) :=
  option_map
    (fun r =>
       let '(w, (p, c)) := r in
       (new_file (kept_prefix prefix :: p) [] w, of_list (entry c (kept_prefix prefix))))
    (new_temporary prefix w).
(** Say whether [r] was made, in [w] if it was not. *)
Definition tried (w : world) (r : option (world * string)) : option (world * option string) :=
  Some match r with Some (w, path) => (w, Some path) | None => (w, None) end.

(** The events of [Effect/TempFile.v].  Where the system's folder for them is not
    there the program ends, with no answer, unless it only tries. *)
Definition perform_tempFileE {T} (e : tempFileE T) (w : world) : option (world * T) :=
  match e in tempFileE T return option (world * T) with
  | CreateTempDir prefix => temporary_folder prefix w
  | CreateTempFile prefix => temporary_file prefix w
  | TryCreateTempDir prefix => tried w (temporary_folder prefix w)
  | TryCreateTempFile prefix => tried w (temporary_file prefix w)
  end.
#[export] Instance tempFileE_model : Modelled world tempFileE := @perform_tempFileE.

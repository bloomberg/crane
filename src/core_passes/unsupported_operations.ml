(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** See [unsupported_operations.mli]. *)

let reason r =
  if Base.Mapping_operation.is_operation_head r then
    match (Base.Mapping_operation.find r).body with
    | Unsupported why -> Some why
    | Structured _ | Statements _ | Text _ -> None
  else None

let refuse ~user r why =
  CErrors.user_err
    Pp.(
      hov 0
        ( str "Crane:" ++ spc () ++ Printer.pr_global user ++ spc () ++ str "uses" ++ spc () ++ Printer.pr_global r
        ++ str "," ++ spc () ++ strbrk why ))

let structure struc =
  let rec check user e =
    ( match e with
    | Core.Expr.Global use -> Option.iter (refuse ~user use.callee) (reason use.callee)
    | _ -> () );
    Base.Core_util.ast_iter (check user) e
  in
  Modutil.struct_iter
    (fun decl ->
      List.iter
        (fun (fd : _ Core.Recursion.Definition.at) -> check fd.entity fd.body)
        (Base.Core_util.term_defs decl) )
    (fun _ -> ())
    (fun _ -> ())
    struc

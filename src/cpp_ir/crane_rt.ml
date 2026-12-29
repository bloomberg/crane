(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

let rc = "crane::rc"
let make_rc = "crane::make_rc"
let child_slot = "crane::child_slot"
let shared_child_slot = "crane::shared_child_slot"
let enable_rc_from_this = "crane::enable_rc_from_this"
let make_rc_reusing = "crane::make_rc_reusing"
let make_rc_reusing_unchecked = "crane::make_rc_reusing_unchecked"
let reuse_step = "crane::reuse_step"
let arena_alloc = "crane::arena_alloc"
let arena_shared_alloc = "crane::arena_shared_alloc"
let arena_make_shared = "crane::arena_make_shared"
let any_cast = "crane_any_cast"
let erase_fn = "crane_erase_fn"
let erase_global = "crane_erase_global"
let call_erased = "crane_call_erased"
let convert = "crane_convert"
let convertible = "crane_convertible"
let source_node = "crane::source_node"
let node_of = "crane::node_of"
let convert_children = "crane::convert_children"
let convert_block_children = "crane::convert_block_children"
let container_cast = "crane_container_cast"
let small_vector = "crane::small_vector"

let nested_stack = "crane::nested_stack"
let lazy_ = "crane::lazy"
let fn = "crane::fn"
let fn_header = "fn.h"
let obj = "crane::obj"
let obj_cast = "crane::any_cast"
let obj_header = "obj.h"
let lazy_header = "lazy.h"
let erasure_header = "crane_fn.h"
let itree = "ITree"
let itree_pointer = "std::shared_ptr"
let itree_header = "crane_itree.h"
let rebind = "crane::rebind_t"
let identity_family = "crane::identity_family"
let arguments_header = "crane_args.h"
let record_arguments = "crane::arguments.assign(argv, argv + argc)"
let constant_tc = "crane::constant_tc"
let variant = "crane::variant"
let variant_header = "crane_variant.h"
let shared_variant = "crane::shared_variant"
let shared_box = "crane::shared_box"
let shared_or = "crane::shared_or_t"
let shared_variant_header = "shared_variant.h"
let shared_block_header = "shared_block.h"
let field = "crane::field"
let field_header = "field.h"
let saturating_add = "crane::saturating_add"
let saturating_sub = "crane::saturating_sub"
let saturating_mul = "crane::saturating_mul"
let saturating_cast = "crane::saturating_cast"
let saturating_header = "saturating.h"

let header_of_name name =
  if List.mem name [saturating_add; saturating_sub; saturating_mul; saturating_cast] then Some saturating_header
  else if List.mem name [node_of; convert_children; convert_block_children] then Some erasure_header
  else None

let headers_written text =
  List.sort_uniq String.compare
    (List.filter_map
       (fun name -> if CString.string_contains ~where:text ~what:name then header_of_name name else None)
       [saturating_add; saturating_sub; saturating_mul; saturating_cast])

let includes =
  [ (erasure_header, [obj_header; fn_header]);
    (itree_header, [obj_header; erasure_header; field_header]);
    (lazy_header, [fn_header]);
    (obj_header, [shared_block_header]);
    (fn_header, [shared_block_header]);
    (field_header, [shared_block_header]);
    (shared_variant_header, [shared_block_header]) ]

let rec includes_header h h' =
  List.exists (fun i -> String.equal i h' || includes_header i h') (Option.default [] (List.assoc_opt h includes))

(* [CRANE_COUNT_RC]: the measurement-only counting shared pointer (count_rc.h). *)
let counting_ptr = "crane::counting_ptr"
let make_counting = "crane::make_counting"

let raw = "crane_raw"

type helper =
  | Make_rc_reusing_unchecked
  | Reuse_step
  | Raw
  | Unbox_field
  | Deep_box
  | Share_child
  | Share_shared_child
  | Apply2
  | Bind_front
      (** [crane::bind_front]: a generic lambda's leading arguments bound,
          where an instantiation passes fewer than its group *)
  | Compact_closure
  | Constant of string
  | Immortal
  | Writable

let name = function
  | Constant _ -> "crane::constant"
  | Immortal -> "crane::immortal"
  | Writable -> "crane::writable"
  | Apply2 -> "crane::apply2"
  | Bind_front -> "crane::bind_front"
  | Compact_closure -> "crane::compact_closure"
  | Make_rc_reusing_unchecked -> make_rc_reusing_unchecked
  | Raw -> raw
  | Unbox_field -> "crane::unbox"
  | Deep_box -> "crane_deep_box"
  | Share_child -> "crane::child"
  | Share_shared_child -> "crane::shared_child"
  | Reuse_step -> reuse_step

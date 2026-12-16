#include "local_fix_schema_alias_any_cast.h"

List<bool> LocalFixSchemaAliasAnyCast::not_null(
    const LocalFixSchemaAliasAnyCast::table_meta &m) {
  auto go_impl =
      [](auto &_self_go, uint64_t j,
         const LocalFixSchemaAliasAnyCast::schema &cs) -> List<bool> {
        auto &&_sv = List<LocalFixSchemaAliasAnyCast::column_def>(
            crane::any_cast<List<crane::obj>>(cs));
        if (std::holds_alternative<
                List<LocalFixSchemaAliasAnyCast::column_def>::Nil>(_sv.v())) {
          return List<bool>::nil();
        } else {
          const auto &[c, tl] =
              std::get<List<LocalFixSchemaAliasAnyCast::column_def>::Cons>(
                  _sv.v());
          return List<bool>::cons(!c.column_nullable && 0 <= j,
                                  _self_go(_self_go, j + 1, *tl));
        }
      };
  uint64_t j0 = 0;
  const LocalFixSchemaAliasAnyCast::schema &cs0 = m.table_schema_of;
  return go_impl(go_impl, j0, cs0);
}

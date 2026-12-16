#include "local_fix_schema_alias_any_cast.h"

List<bool> LocalFixSchemaAliasAnyCast::not_null(
    const LocalFixSchemaAliasAnyCast::table_meta &m) {
  auto go_impl =
      [](auto &_self_go, uint64_t j,
         const List<LocalFixSchemaAliasAnyCast::column_def> &cs) -> List<bool> {
        if (std::holds_alternative<
                List<LocalFixSchemaAliasAnyCast::column_def>::Nil>(cs.v())) {
          return List<bool>::nil();
        }
        const auto &[c, tl] = std::get<
            List<LocalFixSchemaAliasAnyCast::column_def>::Cons>(cs.v());
        return List<bool>::cons(!c.column_nullable && 0 <= j,
                                _self_go(_self_go, j + 1, *tl));
      };
  uint64_t j0 = 0;
  const List<LocalFixSchemaAliasAnyCast::column_def> &cs0 = m.table_schema_of;
  return go_impl(go_impl, j0, cs0);
}

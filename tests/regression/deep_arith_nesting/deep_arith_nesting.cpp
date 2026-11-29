#include "deep_arith_nesting.h"

/// 1200 additions: deeper than clang's 1024-bracket limit.
uint64_t DeepArithNesting::bump(uint64_t x) {
  return [&]() {
    auto _lit0 = x + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit1 = std::move(_lit0) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit2 = std::move(_lit1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit3 = std::move(_lit2) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit4 = std::move(_lit3) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit5 = std::move(_lit4) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit6 = std::move(_lit5) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit7 = std::move(_lit6) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit8 = std::move(_lit7) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit9 = std::move(_lit8) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                 UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit10 = std::move(_lit9) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit11 = std::move(_lit10) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit12 = std::move(_lit11) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit13 = std::move(_lit12) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit14 = std::move(_lit13) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit15 = std::move(_lit14) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit16 = std::move(_lit15) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit17 = std::move(_lit16) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit18 = std::move(_lit17) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit19 = std::move(_lit18) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit20 = std::move(_lit19) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit21 = std::move(_lit20) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit22 = std::move(_lit21) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit23 = std::move(_lit22) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit24 = std::move(_lit23) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit25 = std::move(_lit24) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit26 = std::move(_lit25) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit27 = std::move(_lit26) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit28 = std::move(_lit27) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit29 = std::move(_lit28) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit30 = std::move(_lit29) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit31 = std::move(_lit30) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit32 = std::move(_lit31) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit33 = std::move(_lit32) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit34 = std::move(_lit33) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit35 = std::move(_lit34) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit36 = std::move(_lit35) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit37 = std::move(_lit36) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit38 = std::move(_lit37) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit39 = std::move(_lit38) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit40 = std::move(_lit39) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit41 = std::move(_lit40) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit42 = std::move(_lit41) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit43 = std::move(_lit42) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit44 = std::move(_lit43) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit45 = std::move(_lit44) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit46 = std::move(_lit45) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit47 = std::move(_lit46) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit48 = std::move(_lit47) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit49 = std::move(_lit48) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit50 = std::move(_lit49) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit51 = std::move(_lit50) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit52 = std::move(_lit51) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit53 = std::move(_lit52) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit54 = std::move(_lit53) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit55 = std::move(_lit54) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit56 = std::move(_lit55) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit57 = std::move(_lit56) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit58 = std::move(_lit57) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit59 = std::move(_lit58) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit60 = std::move(_lit59) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit61 = std::move(_lit60) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit62 = std::move(_lit61) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit63 = std::move(_lit62) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit64 = std::move(_lit63) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit65 = std::move(_lit64) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit66 = std::move(_lit65) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit67 = std::move(_lit66) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit68 = std::move(_lit67) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit69 = std::move(_lit68) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit70 = std::move(_lit69) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit71 = std::move(_lit70) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit72 = std::move(_lit71) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit73 = std::move(_lit72) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit74 = std::move(_lit73) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit75 = std::move(_lit74) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit76 = std::move(_lit75) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit77 = std::move(_lit76) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    auto _lit78 = std::move(_lit77) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
                  UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1);
    return std::move(_lit78) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
           UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
           UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) + UINT64_C(1) +
           UINT64_C(1);
  }();
}

#include "global_state.h"

#include <iostream>
#include <sstream>
#include <string>
#include <variant>
#include <vector>

namespace {

int testStatus = 0;

void aSsErT(bool condition, const char *message, int line) {
  if (condition) {
    std::cout << "Error " __FILE__ "(" << line << "): " << message
              << "    (failed)" << std::endl;

    if (0 <= testStatus && testStatus <= 100) {
      ++testStatus;
    }
  }
}

} // namespace

#define ASSERT(X) aSsErT(!(X), #X, __LINE__);

int main() {
  // Test 1: newAndReadBoth returns (5, 6)
  {
    auto result = GlobalStateTests::new_and_read_both_nat();
    ASSERT(result.first == 5);
    ASSERT(result.second == 6);
    std::cout << "Test 1 (new_and_read_both_nat): (" << result.first << ", "
              << result.second << ") PASSED" << std::endl;
  }

  // Test 2: fib_Glob 5 returns 5
  {
    auto result = GlobalStateTests::fib_Glob(5);
    ASSERT(result == 5);
    std::cout << "Test 8 (fib_Glob 5): " << result << " PASSED" << std::endl;
  }

  // Test 3: fib_fun 5 returns 5
  {
    auto result = GlobalStateTests::fib_fun(5);
    ASSERT(result == 5);
    std::cout << "Test 9 (fib_fun 5): " << result << " PASSED" << std::endl;
  }

  // Test 4: counter run four times returns 4
  auto ctr = GlobalStateTests::counter();
  {
    (void)GlobalStateTests::counter_next_mine(ctr.get()); 
    (void)GlobalStateTests::counter_next_mine(ctr.get());
    (void)GlobalStateTests::counter_next_mine(ctr.get());
    (void)GlobalStateTests::counter_next_mine(ctr.get());
    auto result = GlobalStateTests::counter_next_mine(ctr.get());
    ASSERT(result == 4);
    std::cout << "Test 4 (counter repeated 4 is 4): " << result << " PASSED" << std::endl;
  }

  // Test 5: gensym returns "foo5" 
  {
    auto result = GlobalStateTests::gensym(ctr.get(), "foo");
    std::cout << "Test 5 (gensym(ctr,foo) is foo5): " << result << " PASSED" << std::endl;
    ASSERT(result == "foo5");
  }

  // Test 6: two counters are two cells
  {
    auto c1 = GlobalStateTests::counter();
    auto c2 = GlobalStateTests::counter();
    (void)GlobalStateTests::counter_next_mine(c1.get());
    (void)GlobalStateTests::counter_next_mine(c1.get());
    auto result = GlobalStateTests::counter_next_mine(c2.get());
    ASSERT(result == 0);
    std::cout << "Test 6 (fresh counter starts at 0): " << result << std::endl;
  }

  // Test 7: names from a store counter, printed as made (store and console)
  {
    std::ostringstream out;
    std::streambuf *old = std::cout.rdbuf(out.rdbuf());
    auto names = GlobalStateTests::gensyms_io("g", 3);
    std::cout.rdbuf(old);
    std::vector<std::string> got;
    for (const List<std::string> *cur = &names;
         auto *c = std::get_if<List<std::string>::Cons>(&cur->v());
         cur = c->l.get())
      got.push_back(c->a);
    ASSERT((got == std::vector<std::string>{"g0", "g1", "g2"}));
    ASSERT(out.str() == "g0\ng1\ng2\n");
    std::cout << "Test 7 (gensyms_io g 3 printed g0 g1 g2): "
              << (out.str() == "g0\ng1\ng2\n" ? "PASSED" : "FAILED")
              << std::endl;
  }

  if (testStatus == 0) {
    std::cout << "\nAll global state tests passed!" << std::endl;
  } else {
    std::cout << "\n" << testStatus << " test(s) failed!" << std::endl;
  }
  return testStatus;
}

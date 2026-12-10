#include <direct_call_argument_plan.h>

int main() {
  return DirectCallArgumentPlan::select(true, 4) &&
                 !DirectCallArgumentPlan::select(false, 4)
             ? 0
             : 1;
}

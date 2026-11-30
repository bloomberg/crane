#include "switch_default_reads_binding.h"

SwitchDefaultReadsBinding::shade
SwitchDefaultReadsBinding::pick(SwitchDefaultReadsBinding::Color c) {
  SwitchDefaultReadsBinding::Color k = Color::GREEN;
  switch (c) {
  case Color::RED: {
    return shade::shade0(Color::RED, Color::RED);
  }
  default: {
    return shade::shade0(k, k);
  }
  }
}

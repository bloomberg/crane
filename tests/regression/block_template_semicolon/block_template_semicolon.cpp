#include "block_template_semicolon.h"

std::string BlockTemplateSemicolon::read_semicolon_expr() {
  return []() -> std::string {
    std::string _r;
    {
      std::ifstream _f(std::string("path;with;semicolons"));
      std::getline(_f, _r);
    };
    return _r;
  }();
}

std::string BlockTemplateSemicolon::read_semicolon_stmt() {
  std::string s;
  {
    std::ifstream _f(std::string("path;with;semicolons"));
    std::getline(_f, s);
  };
  return (s + std::string(" done")).substr(0, 16777211);
}

std::string BlockTemplateSemicolon::read_normal() {
  std::string s;
  {
    std::ifstream _f(std::string("normal_path.txt"));
    std::getline(_f, s);
  };
  return (s + std::string(" ok")).substr(0, 16777211);
}

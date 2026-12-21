#pragma once
/// @file
/// The operations on strings (`Mapping.Std.Strings`): what Rocq computes of
/// each on pseudo-random strings of a few bytes, so that they often have one
/// another in them, is compared with what the extracted C++ answers; and
/// programs with them are run and proved correct.

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  List<A> rev() const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_rev {
      A x;
    };

    using _frame = std::variant<_call, _after_rev>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = List<A>::nil();
        } else {
          const auto &[x, l_] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_rev{x});
          _stack.emplace_back(_call{l_.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_rev>(_popped));
        _stack.pop_back();
        _result = _result.app(List<A>::cons(std::move(x), List<A>::nil()));
      }
    }
    return _result;
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct Str {
  /// Whether @p s has no bytes.
  static bool is_empty(std::string_view s);
  /// The first position where @p t is in @p s.
  static std::optional<int64_t> find(std::string_view t, std::string_view s);
  /// Whether @p t is in @p s.
  static bool contains(std::string_view t, std::string_view s);
  /// Space, and the control characters that move the cursor: tab, newline,
  /// vertical tab, form feed and carriage return.
  [[gnu::used]] static inline const std::string spaces = " \t\n\013\014\r";
  /// @p s without the `Str::spaces` it starts with.
  static std::string trim_start(std::string_view s);
  /// @p s without the `Str::spaces` it ends with.
  static std::string trim_end(std::string_view s);
  /// @p s without the `Str::spaces` at either end.
  static std::string trim(std::string_view s);
  /// The parts of @p s from @p i on, between occurrences of @p sep.
  static List<std::string> split_from(std::string_view sep, std::string_view s,
                                      int64_t i);
  /// The parts of @p s between the occurrences of @p sep, the empty ones too:
  /// one more than there are of those. All of @p s, if @p sep is empty.
  static List<std::string> split(std::string_view sep, const std::string &s);
  /// What is before the first @p sep in @p s and what is after it.
  static std::optional<std::pair<std::string, std::string>>
  split_first(std::string_view sep, std::string_view s);
  /// The lines of @p s, without their newlines. What is after the last newline
  /// is one, unless it is empty.
  static List<std::string> lines(const std::string &s);
  /// The words of @p s from @p i on.
  static List<std::string> words_from(std::string_view s, int64_t i);
  /// The longest parts of @p s with none of `Str::spaces` in them: none is
  /// empty.
  static List<std::string> words(std::string_view s);
  /// @p s, and @p sep and then the string for each of @p l.
  static std::string join_onto(std::string s, const std::string &sep,
                               const List<std::string> &l);
  /// The strings @p l one after another, with @p sep between them.
  static std::string join(const std::string &sep, const List<std::string> &l);
  /// @p s with @p new_ in the place of each @p old, from the first; as it is,
  /// if @p old is empty.
  static std::string replace_all(std::string_view old, const std::string &new_,
                                 const std::string &s);

  /// @p f of @p a and each byte of @p s from @p i on in turn.
  template <typename A, typename F>
  static A fold_from(F &&f, std::string_view s, A a, int64_t i) {
    A cur_a = std::move(a);
    while (i < static_cast<int64_t>(s.size())) {
      int64_t _next_i = static_cast<int64_t>((static_cast<uint64_t>(i) + 1) &
                                             UINT64_C(9223372036854775807));
      cur_a =
          f(std::move(cur_a),
            static_cast<int64_t>(static_cast<std::size_t>(i) <
                                 s.size() ? static_cast<unsigned char>(
                                                s[static_cast<std::size_t>(i)])
                                          : 0));
      i = _next_i;
    }
    return cur_a;
  }

  /// @p f of @p a and each byte of @p s in turn: `List.fold_left` of its bytes.
  template <typename A, typename F>
  static A fold(F &&f, std::string_view s, A a) {
    return fold_from<A>(f, s, std::move(a), INT64_C(0));
  }

  /// The byte @p b, in lower case if it is an ASCII letter.
  static int64_t lower_byte(int64_t b);
  /// The byte @p b, in upper case if it is an ASCII letter.
  static int64_t upper_byte(int64_t b);
  /// @p s with its ASCII letters in lower case.
  static std::string lower(std::string_view s);
  /// @p s with its ASCII letters in upper case.
  static std::string upper(std::string_view s);
  /// The number whose digits are those of @p n and then the byte @p b, if that
  /// is a digit and it is less than 2^63.
  static std::optional<int64_t> add_digit(std::optional<int64_t> n, int64_t b);
  /// The number that @p s is in decimal. `None` if it has anything but digits,
  /// a sign or a space included (`Str::trim`), or none, or is 2^63 or more.
  static std::optional<int64_t> to_int(std::string_view s);
};

struct StringsTest {
  /// "width = 80".
  static std::optional<std::pair<std::string, int64_t>>
  setting(std::string_view line);
  /// The words of a sentence, the last first.
  static std::string backwards(std::string_view s);
  static std::string join_two(const std::string &sep, const std::string &a,
                              const std::string &b);
  static uint64_t count_parts(std::string_view sep, const std::string &s);

  struct answer {
    // TYPES
    struct Is {
      bool b;
    };

    struct At {
      int64_t i;
    };

    struct Maybe {
      std::optional<int64_t> i;
    };

    struct Text {
      std::string s;
    };

    struct Texts {
      List<std::string> l;
    };

    struct Pair {
      std::optional<std::pair<std::string, std::string>> p;
    };

    using variant_t = std::variant<Is, At, Maybe, Text, Texts, Pair>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    answer() {}

    explicit answer(Is _v) : v_(std::move(_v)) {}

    explicit answer(At _v) : v_(std::move(_v)) {}

    explicit answer(Maybe _v) : v_(std::move(_v)) {}

    explicit answer(Text _v) : v_(std::move(_v)) {}

    explicit answer(Texts _v) : v_(std::move(_v)) {}

    explicit answer(Pair _v) : v_(std::move(_v)) {}

    static answer is(bool b) { return answer(Is{b}); }

    static answer at(int64_t i) { return answer(At{i}); }

    static answer maybe(std::optional<int64_t> i) { return answer(Maybe{i}); }

    static answer text(std::string s) { return answer(Text{std::move(s)}); }

    static answer texts(List<std::string> l) {
      return answer(Texts{std::move(l)});
    }

    static answer pair(std::optional<std::pair<std::string, std::string>> p) {
      return answer(Pair{std::move(p)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K>
    requires std::is_invocable_r_v<P, F &, const bool &> &&
             std::is_invocable_r_v<P, G &, const int64_t &> &&
             std::is_invocable_r_v<P, H &, const std::optional<int64_t> &> &&
             std::is_invocable_r_v<P, I &, const std::string &> &&
             std::is_invocable_r_v<P, J &, const List<std::string> &> &&
             std::is_invocable_r_v<P, K &, const std::optional<std::pair<
                                               std::string, std::string>> &>
  static P answer_rect(F &&is, G &&at, H &&maybe, I &&text, J &&texts, K &&pair,
                       const answer &a) {
    if (std::holds_alternative<answer::Is>(a.v())) {
      const auto &[b] = std::get<answer::Is>(a.v());
      return is(b);
    } else if (std::holds_alternative<answer::At>(a.v())) {
      const auto &[i] = std::get<answer::At>(a.v());
      return at(i);
    } else if (std::holds_alternative<answer::Maybe>(a.v())) {
      const auto &[i] = std::get<answer::Maybe>(a.v());
      return maybe(i);
    } else if (std::holds_alternative<answer::Text>(a.v())) {
      const auto &[s] = std::get<answer::Text>(a.v());
      return text(s);
    } else if (std::holds_alternative<answer::Texts>(a.v())) {
      const auto &[l] = std::get<answer::Texts>(a.v());
      return texts(l);
    } else {
      const auto &[p] = std::get<answer::Pair>(a.v());
      return pair(p);
    }
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K>
  static P answer_rec(F &&is, G &&at, H &&maybe, I &&text, J &&texts, K &&pair,
                      const answer &a) {
    return answer_rect<P>(is, at, maybe, text, texts, pair, a);
  }

  /// A number that is another, as a rule, for another answer.
  static int64_t mix(int64_t h, int64_t b);
  static int64_t mix_text(int64_t h, std::string_view s);
  static int64_t mix_texts(int64_t h, const List<std::string> &l);
  static int64_t mix_answer(int64_t h, const answer &a);
  static int64_t mix_answers(int64_t h, const List<answer> &l);
  /// All of them, on three strings and two positions.
  static List<answer> answers(std::string s, const std::string &t,
                              const std::string &u, int64_t i, int64_t j);
  static int64_t random(int64_t seed);
  static int64_t below(int64_t n, int64_t seed);
  /// Up to @p n of the bytes of @p alphabet.
  static std::string some_bytes(std::string_view alphabet, uint64_t n,
                                int64_t seed);
  [[gnu::used]] static inline const List<std::string> alphabets =
      List<std::string>::of(
          {"ab", "a b", " \na", "aB zZ@[`{", "0123456789", "09",
           std::string("\000\310\377 ", 4), "\t\n\013\014\r a\016\010"});
  /// Positions: some in the string, some past its end, and one that wraps.
  static int64_t some_position(int64_t seed);
  static std::string pick(const List<std::string> &l, int64_t i);
  /// The case numbered @p n: one number for its answers, of which there are
  /// thirty.
  static int64_t case_(int64_t n);
  [[gnu::used]] static inline const List<int64_t> expected = List<int64_t>::of({
      INT64_C(2522871932793975837), INT64_C(2767509382996803063),
      INT64_C(8413021474587013650), INT64_C(200946308121125427),
      INT64_C(6255167919080492896), INT64_C(6637036826914961790),
      INT64_C(8936780120458051274), INT64_C(8105041330434322740),
      INT64_C(5713912544290798050), INT64_C(9105276845635691913),
      INT64_C(5439266032284964654), INT64_C(8367503392700931548),
      INT64_C(4564999958893555847), INT64_C(5577358292219596272),
      INT64_C(1376630204681078099), INT64_C(4525586545350331254),
      INT64_C(2785537752543319693), INT64_C(4091516163094213755),
      INT64_C(7876858862558572055), INT64_C(4284890472111315998),
      INT64_C(2384575187346494263), INT64_C(2480891642446655117),
      INT64_C(5155731648966533149), INT64_C(1820804777458883963),
      INT64_C(2337811512590191980), INT64_C(2099253011539540928),
      INT64_C(5372100992421321551), INT64_C(2920791373170472104),
      INT64_C(7451179303306918236), INT64_C(1201868238985573820),
      INT64_C(710296947293860094), INT64_C(5498574496661209678),
      INT64_C(9212094495445829133), INT64_C(1446769434237617205),
      INT64_C(2209036351550923149), INT64_C(4149842328685882438),
      INT64_C(1268578855079526457), INT64_C(238210905612423542),
      INT64_C(2450268152777533124), INT64_C(7872705655591579805),
      INT64_C(653737143920419237), INT64_C(6558475590371286740),
      INT64_C(7936437387689956285), INT64_C(3929832863965092472),
      INT64_C(8309686459565406843), INT64_C(5257760652354191412),
      INT64_C(8163954900555288834), INT64_C(4646224462867746248),
      INT64_C(1955564538617876463), INT64_C(5322641557013245300),
      INT64_C(5382197721296766693), INT64_C(648194808812551149),
      INT64_C(1963311750627069064), INT64_C(6365941404474697551),
      INT64_C(68553330367915816), INT64_C(3461579478801002950),
      INT64_C(2513819356462803832), INT64_C(6482466410888493300),
      INT64_C(3345847016694439703), INT64_C(7629134311948692912),
      INT64_C(5262395359059786711), INT64_C(2346939580503613478),
      INT64_C(5846422029241154051), INT64_C(1786938559057120495),
      INT64_C(8638567748250247917), INT64_C(3062926093834022268),
      INT64_C(2606703698002538949), INT64_C(4910589557427349471),
      INT64_C(6907706850397879194), INT64_C(6618001847417017249),
      INT64_C(210473570204282394), INT64_C(3006586779586117876),
      INT64_C(5521145509335486822), INT64_C(8791174857620883834),
      INT64_C(5806806512707236500), INT64_C(8727143609306461130),
      INT64_C(6550291696991058076), INT64_C(2773822175512502956),
      INT64_C(7349763820792452049), INT64_C(528570018873790940),
      INT64_C(8366962468831177198), INT64_C(9135613007946150579),
      INT64_C(4544367436066938194), INT64_C(6999283691975704497),
      INT64_C(2725765582928727183), INT64_C(2500335370652820931),
      INT64_C(978469088760460288), INT64_C(5108199209466720276),
      INT64_C(3304922303394040796), INT64_C(7543896325895923648),
      INT64_C(4292429161986693734), INT64_C(7615551225514166702),
      INT64_C(5655891712661307666), INT64_C(1808108827042831405),
      INT64_C(8967190844185964278), INT64_C(4468858899511820730),
      INT64_C(2101785451178296296), INT64_C(4182655153575027692),
      INT64_C(3917746311725760364), INT64_C(8386513237911328507),
      INT64_C(3411735772240880110), INT64_C(5257748775842568778),
      INT64_C(558012383528343990), INT64_C(5966482316637495302),
      INT64_C(799758895646765647), INT64_C(7252067690862866598),
      INT64_C(1758025452973247164), INT64_C(406321420086229340),
      INT64_C(7006873536527704190), INT64_C(5020425529848652307),
      INT64_C(5744191604926912594), INT64_C(148802226272447635),
      INT64_C(7343933448834932383), INT64_C(1360400778750280827),
      INT64_C(7245496785560986992), INT64_C(856662287816713709),
      INT64_C(5060656182647471894), INT64_C(929956046416500680),
      INT64_C(8729121854672247487), INT64_C(5200109946454234810),
      INT64_C(7693706448394964641), INT64_C(4675970046915259328),
      INT64_C(8696047595229794497), INT64_C(970254428755826854),
      INT64_C(4850258523107019679), INT64_C(1840127863879629813),
      INT64_C(8522972240773008682), INT64_C(9182143758338003448),
      INT64_C(4783978773815850340), INT64_C(1110339790513052390),
      INT64_C(1038228917954340045), INT64_C(5708193610988522996),
      INT64_C(4285368902812374025), INT64_C(5461649712044546851),
      INT64_C(2393447117339720119), INT64_C(6528724809440137678),
      INT64_C(8111495534870454143), INT64_C(4328615575728238416),
      INT64_C(6015005047650136774), INT64_C(5351823095088975373),
      INT64_C(3271204409431901979), INT64_C(7135087207342634334),
      INT64_C(8582768348927341371), INT64_C(8484148244137090497),
      INT64_C(4394645811113416489), INT64_C(4769330420553727910),
      INT64_C(8406478391998837356), INT64_C(7592910402738234377),
      INT64_C(5335127762513485750), INT64_C(3326680511422439073),
      INT64_C(8480496662226076367), INT64_C(3785300701267185330),
      INT64_C(2440276403725675691), INT64_C(4425629288285022843),
      INT64_C(7035476798664523110), INT64_C(1968743118476479773),
      INT64_C(5611954563063773881), INT64_C(2913701237787157856),
      INT64_C(6406683319386561273), INT64_C(4293798794540315445),
      INT64_C(4939751455674480966), INT64_C(6020824692623600219),
      INT64_C(6214876752293315669), INT64_C(2054011507269960278),
      INT64_C(8156384974160325997), INT64_C(2546676823825099055),
      INT64_C(4300496809098771512), INT64_C(6986872712924768980),
      INT64_C(133969200404535751), INT64_C(9003809565673190787),
      INT64_C(2564108216147408960), INT64_C(7106973730523977459),
      INT64_C(1638304722226166405), INT64_C(8045557312214338003),
      INT64_C(8843853187693379513), INT64_C(8657194265801590496),
      INT64_C(4596661062963323754), INT64_C(3933332312098145822),
      INT64_C(8430153071159150899), INT64_C(8613073233963030515),
      INT64_C(5347501547895113470), INT64_C(8268827274214890682),
      INT64_C(4835428234958811970), INT64_C(3904408294662524233),
      INT64_C(3360314232920433696), INT64_C(2601755870215498484),
      INT64_C(4147068927606732347), INT64_C(8985120879670918345),
      INT64_C(7834078620196800528), INT64_C(3084791035221430034),
      INT64_C(4356631397640163185), INT64_C(5910530222679867871),
      INT64_C(7737703611908115691), INT64_C(7812029904037569648),
      INT64_C(8181220047121988212), INT64_C(4804226506747937675),
      INT64_C(6512091528348277557), INT64_C(7117832591776077111),
      INT64_C(327433863533382461), INT64_C(2568978476724107486),
      INT64_C(1817815908298617406), INT64_C(6819966207592927393),
      INT64_C(1102954616604976986), INT64_C(1672311546060333488),
      INT64_C(6265556183197998702), INT64_C(4413643754491339111),
      INT64_C(4921973770550183388), INT64_C(2296360979605135794),
      INT64_C(8698419261911857284), INT64_C(6980806009616991242),
      INT64_C(59920937476027007), INT64_C(4097440959935847194),
      INT64_C(8568329946378577316), INT64_C(8942677097123084494),
      INT64_C(6446440524642582824), INT64_C(7627251271356574184),
      INT64_C(6427764395821122652), INT64_C(6588913611224565801),
      INT64_C(3578462061947417109), INT64_C(5388790640138237352),
      INT64_C(5095101084384072571), INT64_C(3779742942325013545),
      INT64_C(2525206773370539608), INT64_C(6772624805891421420),
      INT64_C(6858068810728517995), INT64_C(6839962098055637616),
      INT64_C(3228595247822374373), INT64_C(96572617248234203),
      INT64_C(4238560171449150553), INT64_C(4344972476418137364),
      INT64_C(2081179377641235373), INT64_C(7382859555866337239),
      INT64_C(6274936472079784186), INT64_C(244623993159275439),
      INT64_C(5537063297899193222), INT64_C(3433709544581150432),
      INT64_C(7597401816075909403), INT64_C(3041057330590713712),
      INT64_C(3667099488641820565), INT64_C(9034916136840235853),
      INT64_C(7452681039328456069), INT64_C(7516844552689088385),
      INT64_C(4594587280510867220), INT64_C(1969686425543497238),
      INT64_C(7363208142696432441), INT64_C(601180335066891297),
      INT64_C(2957775472221426616), INT64_C(7628658473558536635),
      INT64_C(7796897296589621632), INT64_C(4977601353251323852),
      INT64_C(7975206542468941999), INT64_C(7324793207047051864),
      INT64_C(5096005776345540542), INT64_C(144728491627985865),
      INT64_C(544505008775776984), INT64_C(4079291591955125064),
      INT64_C(1198608572649466225), INT64_C(4099187329243455950),
      INT64_C(2460977463508608222), INT64_C(8604035113644436383),
      INT64_C(3969017732453209384), INT64_C(967110461850598605),
      INT64_C(849868013219904098), INT64_C(6654458261291993226),
      INT64_C(3616266114099541747), INT64_C(7948556937966601823),
      INT64_C(3430562874663813786), INT64_C(8532780865869175518),
      INT64_C(8933739438252171727), INT64_C(8302056089332944059),
      INT64_C(5280424300520887119), INT64_C(456513682855894117),
      INT64_C(5737818738470878524), INT64_C(994668183021568426),
      INT64_C(7403626773330305994), INT64_C(1968995271223201299),
      INT64_C(4567893698472417633), INT64_C(2130861894899195598),
      INT64_C(3420340557205150435), INT64_C(8204362313119978378),
      INT64_C(8554377227245250982), INT64_C(6875961988452892080),
      INT64_C(4916546010104952283), INT64_C(5935661572143671083),
      INT64_C(3849577005191205700), INT64_C(6140617275293756706),
      INT64_C(1971769040992981819), INT64_C(5210391239097117971),
      INT64_C(6199846954639876608), INT64_C(6519327017902950111),
      INT64_C(7363501834255686095), INT64_C(2420799650740396505),
      INT64_C(3122681838439216449), INT64_C(1766509721227474318),
      INT64_C(8269206118689209864), INT64_C(2268818991226217363),
      INT64_C(5047338949516330558), INT64_C(4195039290778512106),
      INT64_C(3123871858099996283), INT64_C(8574446687182451418),
      INT64_C(766654457049336589), INT64_C(393871883539843739),
      INT64_C(1999535285535620410), INT64_C(4412944024223407041),
      INT64_C(3216179321598187547), INT64_C(4817061486487093869),
      INT64_C(8352007379440410323), INT64_C(3312085535870343079),
      INT64_C(3226626533361217715), INT64_C(5364133206474900903),
      INT64_C(6762769752607421832), INT64_C(5972410290812912541),
      INT64_C(4539750726506887554), INT64_C(6118450341272936319),
      INT64_C(2136297068493807074), INT64_C(677894075996993037),
      INT64_C(237272066452656087), INT64_C(6743933928971196354),
      INT64_C(6367212035302377050), INT64_C(8499607475587788793),
      INT64_C(5554829088865876464), INT64_C(9118329184735260348),
      INT64_C(5007755273392854235), INT64_C(5815213067040511667),
      INT64_C(1913378161781892469), INT64_C(2240502402896619628),
      INT64_C(3812693181975599360), INT64_C(3103674531316841320),
      INT64_C(2513535113485076325), INT64_C(3083251264418096083),
      INT64_C(2162093998774507887), INT64_C(22160954491939845),
      INT64_C(2384946858170586242), INT64_C(7367722984666977069),
      INT64_C(4302042570077507810), INT64_C(5016150294915024344),
      INT64_C(3926480133760160839), INT64_C(3787344144756128610),
      INT64_C(5350077286549348737), INT64_C(4978528603588698378),
      INT64_C(2256348627241592069), INT64_C(7170053983923841691),
      INT64_C(3480825548889906836), INT64_C(475293304509002449),
      INT64_C(5626837462205278397), INT64_C(911155205253874341),
      INT64_C(5097272953866501203), INT64_C(5151266049518003808),
      INT64_C(856419980191234860), INT64_C(2004587550665286352),
      INT64_C(2139301239360693139), INT64_C(1805558666264257613),
      INT64_C(811878985382730362), INT64_C(2499889712175560204),
      INT64_C(2999271862221834434), INT64_C(1827561827901741333),
      INT64_C(4579339257191623267), INT64_C(1024021896751257940),
      INT64_C(249817307667468211), INT64_C(2583060764716831350),
      INT64_C(7494415345589153909), INT64_C(977177545587843828),
      INT64_C(2739247420130940930), INT64_C(5780973176487845312),
      INT64_C(2846590400391800999), INT64_C(4073605881684117405),
      INT64_C(8385116056152520465), INT64_C(1313448824141550270),
      INT64_C(3407498536335192034), INT64_C(6041864440824313971),
      INT64_C(3094868857741369828), INT64_C(8589831462779418931),
      INT64_C(7545612256881984805), INT64_C(8871602244612188579),
      INT64_C(8890846353558645426), INT64_C(8857825339511034707),
      INT64_C(6736950449483508665), INT64_C(7562335394308155439),
      INT64_C(6964505388656995781), INT64_C(8453728634820591972),
      INT64_C(667525677538851338), INT64_C(6130388711566813286),
      INT64_C(5592180092431212657), INT64_C(6267131723033742316),
      INT64_C(6165468736554541645), INT64_C(4855816185661355371),
      INT64_C(4252972135500556662), INT64_C(6535213152314715565),
      INT64_C(2528861914205419563), INT64_C(7138966115100237419),
      INT64_C(5194624487398926186), INT64_C(961978765644062222),
      INT64_C(6269260096103574731), INT64_C(8826322370143210009),
      INT64_C(8050783116245537491), INT64_C(1676738338916542771),
      INT64_C(1727726817928086845), INT64_C(4354392115225648045),
      INT64_C(2960350457957225432), INT64_C(298387462699206602)});
  /// The number of the first case from @p n on with another answer.
  static std::optional<int64_t> first_difference(int64_t n,
                                                 const List<int64_t> &l);
  static std::optional<int64_t> differs();
};

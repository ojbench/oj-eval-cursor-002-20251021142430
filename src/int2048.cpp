#include "int2048.h"

namespace sjtu {

// ===== Helper utilities (internal) =====
namespace {
  static const int BASE = 10000;            // 10^4
  static const int BASE_WIDTH = 4;          // digits per limb

  inline int sgn(bool negative, bool isZero) { return isZero ? 0 : (negative ? -1 : 1); }
}

// ===== Core helpers on digits =====
void int2048::trim_leading_zeroes() {
  while (!digits.empty() && digits.back() == 0) digits.pop_back();
  if (digits.empty()) negative = false;
}

int int2048::compare_abs(const int2048 &other) const {
  if (digits.size() != other.digits.size()) return digits.size() < other.digits.size() ? -1 : 1;
  for (int i = static_cast<int>(digits.size()) - 1; i >= 0; --i) {
    if (digits[i] != other.digits[i]) return digits[i] < other.digits[i] ? -1 : 1;
  }
  return 0;
}

int2048 &int2048::add_abs(const int2048 &other) {
  int carry = 0;
  size_t maxn = digits.size() > other.digits.size() ? digits.size() : other.digits.size();
  if (digits.size() < maxn) digits.resize(maxn, 0);
  for (size_t i = 0; i < maxn; ++i) {
    long long sum = static_cast<long long>(digits[i]) + (i < other.digits.size() ? other.digits[i] : 0) + carry;
    digits[i] = static_cast<int>(sum % BASE);
    carry = static_cast<int>(sum / BASE);
  }
  if (carry) digits.push_back(carry);
  return *this;
}

int2048 &int2048::sub_abs(const int2048 &other) {
  // Precondition: |*this| >= |other|
  int carry = 0;
  for (size_t i = 0; i < digits.size(); ++i) {
    long long cur = static_cast<long long>(digits[i]) - (i < other.digits.size() ? other.digits[i] : 0) - carry;
    if (cur < 0) { cur += BASE; carry = 1; } else { carry = 0; }
    digits[i] = static_cast<int>(cur);
  }
  trim_leading_zeroes();
  return *this;
}

// ===== Naive multiplication =====
static std::vector<int> multiply_naive(const std::vector<int> &a, const std::vector<int> &b) {
  if (a.empty() || b.empty()) return {};
  std::vector<long long> tmp(a.size() + b.size());
  for (size_t i = 0; i < a.size(); ++i) {
    long long carry = 0;
    for (size_t j = 0; j < b.size(); ++j) {
      long long cur = tmp[i + j] + static_cast<long long>(a[i]) * b[j] + carry;
      tmp[i + j] = cur % BASE;
      carry = cur / BASE;
    }
    tmp[i + b.size()] += carry;
  }
  std::vector<int> res(tmp.size());
  for (size_t i = 0; i < tmp.size(); ++i) res[i] = static_cast<int>(tmp[i]);
  while (!res.empty() && res.back() == 0) res.pop_back();
  return res;
}

// ===== Division (Knuth-like, base 1e4) =====
static int normalize_factor(int v_last) {
  // d = floor(BASE / (v_last + 1)) ensures normalized divisor
  return BASE / (v_last + 1);
}

static void multiply_small(std::vector<int> &a, int m) {
  long long carry = 0;
  for (size_t i = 0; i < a.size(); ++i) {
    long long cur = static_cast<long long>(a[i]) * m + carry;
    a[i] = static_cast<int>(cur % BASE);
    carry = cur / BASE;
  }
  while (carry) { a.push_back(static_cast<int>(carry % BASE)); carry /= BASE; }
}

static int divide_small(std::vector<int> &a, int m) {
  long long rem = 0;
  for (int i = static_cast<int>(a.size()) - 1; i >= 0; --i) {
    long long cur = a[i] + rem * BASE;
    a[i] = static_cast<int>(cur / m);
    rem = cur % m;
  }
  while (!a.empty() && a.back() == 0) a.pop_back();
  return static_cast<int>(rem);
}

static void div_mod_abs(const std::vector<int> &u_in, const std::vector<int> &v_in,
                        std::vector<int> &q_out, std::vector<int> &r_out) {
  // Assume v_in != 0
  if (u_in.size() < v_in.size()) {
    q_out.clear();
    r_out = u_in;
    return;
  }
  std::vector<int> u = u_in;
  std::vector<int> v = v_in;
  if (v.size() == 1) {
    // Single-limb divisor: fast path
    q_out = u;
    int rem = divide_small(q_out, v[0]);
    r_out.clear();
    if (rem) r_out.push_back(rem);
    return;
  }
  int d = normalize_factor(v.back());
  if (d > 1) { multiply_small(u, d); multiply_small(v, d); }
  if (u.size() == v.size()) u.push_back(0); // ensure u has extra limb
  size_t n = v.size();
  size_t m = u.size() - n; // m >= 1
  q_out.assign(m, 0);

  // Helper to get limb safely
  auto get = [&](const std::vector<int> &arr, size_t idx) -> long long {
    return idx < arr.size() ? arr[idx] : 0LL;
  };

  for (int j = static_cast<int>(m) - 1; j >= 0; --j) {
    // Estimate q_hat from top 2-3 limbs
    long long ujn = get(u, j + n);
    long long ujn1 = get(u, j + n - 1);
    long long ujn2 = get(u, j + n - 2);
    long long vnm1 = v[n - 1];
    long long vnm2 = v[n - 2];

    __int128 numerator = (__int128)ujn * BASE + ujn1;
    long long qhat = static_cast<long long>(numerator / vnm1);
    long long rhat = static_cast<long long>(numerator % vnm1);
    if (qhat >= BASE) { qhat = BASE - 1; rhat = static_cast<long long>(ujn1 + vnm1); }
    while (qhat * vnm2 > (__int128)rhat * BASE + ujn2) {
      --qhat;
      rhat += vnm1;
      if (rhat >= BASE) break;
    }

    // Multiply and subtract qhat * v from u segment starting at j
    long long borrow = 0;
    long long carry = 0;
    for (size_t i = 0; i < n; ++i) {
      __int128 prod = (__int128)qhat * v[i] + carry;
      long long p = static_cast<long long>(prod % BASE);
      carry = static_cast<long long>(prod / BASE);
      long long cur = u[j + i] - p - borrow;
      if (cur < 0) { cur += BASE; borrow = 1; } else borrow = 0;
      u[j + i] = static_cast<int>(cur);
    }
    long long cur = u[j + n] - carry - borrow;
    bool too_big = (cur < 0);
    u[j + n] = static_cast<int>((cur + (too_big ? BASE : 0)) % BASE);

    if (too_big) {
      // qhat was too big; decrement and add back v
      --qhat;
      long long c = 0;
      for (size_t i = 0; i < n; ++i) {
        long long s = u[j + i] + v[i] + c;
        if (s >= BASE) { u[j + i] = static_cast<int>(s - BASE); c = 1; } else { u[j + i] = static_cast<int>(s); c = 0; }
      }
      u[j + n] += static_cast<int>(c);
    }
    q_out[j] = static_cast<int>(qhat);
  }

  // Remainder in u[0..n-1]; undo normalization
  r_out.assign(u.begin(), u.begin() + static_cast<long long>(n));
  if (d > 1 && !r_out.empty()) divide_small(r_out, d);
  while (!q_out.empty() && q_out.back() == 0) q_out.pop_back();
  while (!r_out.empty() && r_out.back() == 0) r_out.pop_back();
}

// ===== Constructors =====
int2048::int2048() : negative(false) {}

int2048::int2048(long long x) { *this = int2048(); if (x < 0) { negative = true; x = -x; } while (x) { digits.push_back(static_cast<int>(x % BASE)); x /= BASE; } }

int2048::int2048(const std::string &s) { read(s); }

int2048::int2048(const int2048 &other) = default;

// ===== Basic operations =====
void int2048::read(const std::string &s) {
  digits.clear(); negative = false;
  size_t i = 0; while (i < s.size() && std::isspace(static_cast<unsigned char>(s[i]))) ++i;
  if (i < s.size() && (s[i] == '+' || s[i] == '-')) { negative = (s[i] == '-'); ++i; }
  while (i < s.size() && std::isspace(static_cast<unsigned char>(s[i]))) ++i;
  // collect continuous digits
  std::string num;
  while (i < s.size() && s[i] >= '0' && s[i] <= '9') { num.push_back(s[i]); ++i; }
  // remove leading zeros
  size_t nz = 0; while (nz < num.size() && num[nz] == '0') ++nz;
  if (nz == num.size()) { digits.clear(); negative = false; return; }
  num = num.substr(nz);
  for (int pos = static_cast<int>(num.size()); pos > 0; pos -= BASE_WIDTH) {
    int start = std::max(0, pos - BASE_WIDTH);
    int val = 0;
    for (int k = start; k < pos; ++k) { val = val * 10 + (num[k] - '0'); }
    digits.push_back(val);
  }
  trim_leading_zeroes();
}

void int2048::print() {
  if (digits.empty()) { std::cout << 0; return; }
  if (negative) std::cout << '-';
  std::cout << digits.back();
  for (int i = static_cast<int>(digits.size()) - 2; i >= 0; --i) {
    char buf[8];
    std::snprintf(buf, sizeof(buf), "%0*d", BASE_WIDTH, digits[i]);
    std::cout << buf;
  }
}

int2048 &int2048::add(const int2048 &b) {
  if (b.digits.empty()) return *this;
  if (digits.empty()) { *this = b; return *this; }
  if (negative == b.negative) {
    add_abs(b);
  } else {
    int cmp = compare_abs(b);
    if (cmp == 0) { digits.clear(); negative = false; }
    else if (cmp > 0) { sub_abs(b); } else { int2048 tmp = b; tmp.sub_abs(*this); *this = tmp; }
  }
  return *this;
}

int2048 add(int2048 a, const int2048 &b) { a.add(b); return a; }

int2048 &int2048::minus(const int2048 &b) {
  if (b.digits.empty()) return *this;
  if (digits.empty()) { *this = b; this->negative = !this->negative; return *this; }
  if (negative != b.negative) {
    add_abs(b);
  } else {
    int cmp = compare_abs(b);
    if (cmp == 0) { digits.clear(); negative = false; }
    else if (cmp > 0) { sub_abs(b); } else { int2048 tmp = b; tmp.sub_abs(*this); tmp.negative = !tmp.negative; *this = tmp; }
  }
  return *this;
}

int2048 minus(int2048 a, const int2048 &b) { a.minus(b); return a; }

// ===== Operators =====
int2048 int2048::operator+() const { return *this; }

int2048 int2048::operator-() const { int2048 r(*this); if (!r.digits.empty()) r.negative = !r.negative; return r; }

int2048 &int2048::operator=(const int2048 &rhs) = default;

int2048 &int2048::operator+=(const int2048 &rhs) { return add(rhs); }

int2048 operator+(int2048 a, const int2048 &b) { a += b; return a; }

int2048 &int2048::operator-=(const int2048 &rhs) { return minus(rhs); }

int2048 operator-(int2048 a, const int2048 &b) { a -= b; return a; }

int2048 &int2048::operator*=(const int2048 &rhs) {
  if (digits.empty() || rhs.digits.empty()) { digits.clear(); negative = false; return *this; }
  std::vector<int> prod = multiply_naive(digits, rhs.digits);
  digits.swap(prod);
  negative = (negative != rhs.negative) && !digits.empty();
  trim_leading_zeroes();
  return *this;
}

int2048 operator*(int2048 a, const int2048 &b) { a *= b; return a; }

int2048 &int2048::operator/=(const int2048 &rhs) {
  // Floor division
  if (rhs.digits.empty()) return *this; // undefined, but tests guarantee no zero divisor
  if (digits.empty()) { negative = false; return *this; }
  int sign_a = negative ? -1 : 1;
  int sign_b = rhs.negative ? -1 : 1;
  int2048 ua = *this; ua.negative = false;
  int2048 ub = rhs; ub.negative = false;
  std::vector<int> q, r;
  div_mod_abs(ua.digits, ub.digits, q, r);
  int2048 q0; q0.digits = std::move(q); q0.trim_leading_zeroes(); q0.negative = (sign_a * sign_b < 0) && !q0.digits.empty();
  bool has_remainder = !r.empty();
  if (has_remainder && (sign_a * sign_b < 0)) {
    q0 -= int2048(1); // move toward -infinity
  }
  *this = q0;
  trim_leading_zeroes();
  return *this;
}

int2048 operator/(int2048 a, const int2048 &b) { a /= b; return a; }

int2048 &int2048::operator%=(const int2048 &rhs) {
  if (rhs.digits.empty()) return *this; // undefined per assignment guarantees
  if (digits.empty()) { negative = false; return *this; }
  // r = x - floor(x/y) * y
  int2048 q = *this; q /= rhs; // uses floor division
  int2048 prod = q * rhs;
  *this = minus(*this, prod);
  return *this;
}

int2048 operator%(int2048 a, const int2048 &b) { a %= b; return a; }

// ===== Stream I/O =====
std::istream &operator>>(std::istream &is, int2048 &x) {
  std::string s; is >> s; x.read(s); return is;
}

std::ostream &operator<<(std::ostream &os, const int2048 &x) {
  if (x.digits.empty()) { os << 0; return os; }
  if (x.negative) os << '-';
  os << x.digits.back();
  for (int i = static_cast<int>(x.digits.size()) - 2; i >= 0; --i) {
    char buf[8];
    std::snprintf(buf, sizeof(buf), "%0*d", BASE_WIDTH, x.digits[i]);
    os << buf;
  }
  return os;
}

// ===== Comparisons =====
bool operator==(const int2048 &a, const int2048 &b) {
  return a.negative == b.negative && a.digits == b.digits;
}

bool operator!=(const int2048 &a, const int2048 &b) { return !(a == b); }

bool operator<(const int2048 &a, const int2048 &b) {
  if (a.digits.empty() && b.digits.empty()) return false;
  if (a.negative != b.negative) return a.negative;
  int cmp = a.compare_abs(b);
  return a.negative ? (cmp > 0) : (cmp < 0);
}

bool operator>(const int2048 &a, const int2048 &b) { return b < a; }
bool operator<=(const int2048 &a, const int2048 &b) { return !(b < a); }
bool operator>=(const int2048 &a, const int2048 &b) { return !(a < b); }

} // namespace sjtu

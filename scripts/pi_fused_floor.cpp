// Johl Brown / DASHI Paper 9 experiment. Source lineage, proof and scope
// in Docs/proofs/TowerHornerPull.md. Requires the classical Chudnovsky identity.
#include <gmpxx.h>
#include <openssl/sha.h>
#include <sys/resource.h>
#include <chrono>
#include <charconv>
#include <iomanip>
#include <iostream>
#include <string_view>
using Z = mpz_class;
using Clock = std::chrono::steady_clock;
const Z C24 = Z(640320)*640320*640320/24;

struct Triple { Z p, q, t; };
Triple leaf(unsigned i) {
    if (!i) return {1,1,13591409};
    Z p = Z(-1)*(2*i-1)*(6*i-5)*(6*i-1);
    return {p, C24*i*i*i, p*(13591409+Z(545140134)*i)};
}
Triple split(unsigned a, unsigned b) {
    if (b-a == 1) return leaf(a);
    unsigned m = (a+b)/2;
    auto l = split(a,m), r = split(m,b);
    l.t *= r.q;
    mpz_addmul(l.t.get_mpz_t(), l.p.get_mpz_t(), r.t.get_mpz_t());
    l.p *= r.p;
    l.q *= r.q;
    return l;
}

struct Box { Z q, dq, low, width; };
Box endpoints(unsigned n, unsigned keep) {
    auto s = split(0,n), next = leaf(n);
    s.q *= next.q;
    s.t *= next.q;
    next.t *= s.p;
    Z other = s.t + next.t;
    if (other < s.t) swap(other,s.t);
    // Round the shared denominator and both series numerators outwards.
    auto len = mpz_sizeinbase(s.q.get_mpz_t(),2);
    auto shift = len > keep ? len-keep : 0;
    Z upper;
    mpz_cdiv_q_2exp(upper.get_mpz_t(),s.q.get_mpz_t(),shift);
    s.q >>= shift;
    s.t >>= shift;
    mpz_cdiv_q_2exp(other.get_mpz_t(),other.get_mpz_t(),shift);
    return {s.q,upper-s.q,s.t,other-s.t};
}

bool attempt(unsigned d, unsigned n, unsigned guard, Z& y) {
    // 3322/1000 > log2(10). Precision planning never decides acceptance.
    auto b = endpoints(n, unsigned((3322ULL*d+999)/1000)+guard);
    if (b.low <= 0 || b.q <= 0 || b.width < 0) return false;
    Z root, rem;
    mpz_ui_pow_ui(root.get_mpz_t(),10,2*d);
    root *= 10005;
    root *= 426880;
    root *= 426880;
    root <<= 2*guard;
    mpz_sqrt(root.get_mpz_t(),root.get_mpz_t());
    b.low <<= guard;
    b.width <<= guard;
    Z denom = b.low+b.width, num = root*b.q;
    mpz_fdiv_qr(y.get_mpz_t(),rem.get_mpz_t(),num.get_mpz_t(),denom.get_mpz_t());
    // Upper numerator minus y times lower denominator, reusing the remainder.
    rem += root*b.dq;
    rem += b.q;
    rem += b.dq;
    rem += y*b.width;
    return rem < b.low;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::string_view arg(argv[1]);
    unsigned d;
    auto end = arg.data()+arg.size();
    auto parsed = std::from_chars(arg.data(),end,d);
    if (parsed.ec != std::errc{} || parsed.ptr != end || !d || d>100000000) return 2;
    auto start = Clock::now();
    Z y;
    for (unsigned guard : {64u,128u,256u,512u}) {
        unsigned n = unsigned(1000ULL*d/14181)+3+guard/32;
        if (!attempt(d,n,guard,y)) continue;
        auto out = y.get_str();
        unsigned char hash[32];
        SHA256(reinterpret_cast<const unsigned char*>(out.data()),out.size(),hash);
        double ms = std::chrono::duration<double,std::milli>(Clock::now()-start).count();
        rusage ru{};
        getrusage(RUSAGE_SELF,&ru);
        std::cout << "SUMMARY mode=fused digits=" << d << " terms=" << n
                  << " guard=" << guard << " median_ms=" << std::fixed << std::setprecision(4)
                  << ms << " peak_rss_kib=" << ru.ru_maxrss << " hash=" << std::hex << std::setfill('0');
        for (auto x : hash) std::cout << std::setw(2) << unsigned(x);
        std::cout << '\n';
        return 0;
    }
    std::cerr << "unresolved interval\n";
    return 1;
}

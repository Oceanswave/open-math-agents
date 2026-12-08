// Select two strict exterior Farey ancestors whose one-sided arcs enclose the terminal cell.
#include <gmpxx.h>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
struct Side { long a,b; mpz_class q; };
int main(int argc,char** argv) {
    if (argc!=2) return 2;
    std::ifstream in(argv[1]);
    unsigned long n;
    if (!(in>>n)) return 3;
    in.ignore(std::numeric_limits<std::streamsize>::max(),'\n');
    std::string line;
    auto discard=[&](){in.ignore(std::numeric_limits<std::streamsize>::max(),'\n');};
    auto read=[&](){
        if (!std::getline(in,line) || line.empty()) throw std::runtime_error("missing denominator");
        return mpz_class(line,16);
    };
    discard(); const mpz_class B=read();
    discard(); const mpz_class D=read();
    Side l{1,0,B}, r{0,1,D};
    bool left=false,right=false;
    for (unsigned depth=0;depth<50 && !(left&&right);++depth) {
        if (!left && l.a>0 && l.b<0 && l.q*l.a<D) {
            if (mpz_popcount(l.q.get_mpz_t())==1) throw std::runtime_error("boundary denominator is a power of two");
            std::cout<<"left "<<depth<<" "<<l.a<<" "<<l.b<<" "<<mpz_sizeinbase(l.q.get_mpz_t(),2)-1<<"\n";
            left=true;
        }
        if (!right && r.a<0 && r.b>0 && r.q*r.b<B) {
            if (mpz_popcount(r.q.get_mpz_t())==1) throw std::runtime_error("boundary denominator is a power of two");
            std::cout<<"right "<<depth<<" "<<r.a<<" "<<r.b<<" "<<mpz_sizeinbase(r.q.get_mpz_t(),2)-1<<"\n";
            right=true;
        }
        if (l.q>r.q) { l.a-=r.a;l.b-=r.b;l.q-=r.q; }
        else { r.a-=l.a;r.b-=l.b;r.q-=l.q; }
    }
    if (!(left&&right)) throw std::runtime_error("no exterior pair in the tested depth");
    return 0;
}


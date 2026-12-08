// Extend a certified lower fixed-point interval using integers and balanced matrix products.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>

struct Matrix { mpz_class a,b,c,d; };
Matrix product(const Matrix& u,const Matrix& v) {
    return {u.a*v.a+u.b*v.c, u.a*v.b+u.b*v.d, u.c*v.a+u.d*v.c, u.c*v.b+u.d*v.d};
}
Matrix word_matrix(std::string_view s) {
    if (s.size()<=40) {
        unsigned long a=1,b=0,c=0,d=1;
        for (char digit:s) {
            if (digit=='0') { b+=a; d+=c; }
            else if (digit=='1') { a+=b; c+=d; }
            else throw std::runtime_error("invalid bit");
        }
        return {a,b,c,d};
    }
    auto pos=s.size()/2;
    return product(word_matrix(s.substr(0,pos)),word_matrix(s.substr(pos)));
}
struct Cell { unsigned long n; mpz_class a,b,c,d,j; };
void write_cell(const Cell& s,const std::string& path) {
    std::ofstream stream(path);
    stream<<s.n<<"\n"<<std::hex<<s.a<<"\n"<<s.b<<"\n"<<s.c<<"\n"<<s.d<<"\n"<<s.j<<"\n";
    if (!stream) throw std::runtime_error("could not write cell");
}
int main(int argc,char**argv) {
    if (argc!=4) { std::cerr<<"initial-cell target output-prefix\n"; return 2; }
    Cell s;
    std::ifstream initial(argv[1]);
    initial>>s.n>>std::hex>>s.a>>s.b>>s.c>>s.d>>s.j;
    if (!initial || s.b*s.c-s.a*s.d!=1) return 3;
    unsigned long target=std::stoul(argv[2]);
    std::string name=argv[3];
    std::ofstream bits(name+"-tail.txt");
    while (s.n<target) {
        unsigned long end=std::min(target,s.n+s.n/10);
        mpz_class j,r,M,area=s.b*s.d,den=s.b+s.d,square=den*den;
        bool safe=false;
        for (;end>s.n;end=s.n+(end-s.n)/2) {
            M=mpz_class(1)<<end;
            mpz_class scaled=s.a<<end;
            mpz_fdiv_qr(j.get_mpz_t(),r.get_mpz_t(),scaled.get_mpz_t(),s.b.get_mpz_t());
            mpz_class upper=(j+1)*s.d-(s.c<<end);
            if (r*square>M*s.b && upper*square>M*s.d && area>6*M && (j>>(end-s.n))==s.j) { safe=true;break; }
        }
        if (!safe) { write_cell(s,name+"-stalled.hex");return 4; }
        mpz_class low=j-(s.j<<(end-s.n));
        std::string data=low.get_str(2);
        if (data.size()>end-s.n) return 5;
        data.insert(0,end-s.n-data.size(),'0');
        auto w=word_matrix(data);
        if (w.a*w.d-w.b*w.c!=1) return 6;
        Matrix shifted=product({s.a,s.c,s.b,s.d},w);
        s={end,std::move(shifted.a),std::move(shifted.c),std::move(shifted.b),std::move(shifted.d),std::move(j)};
        if (s.b*s.c-s.a*s.d!=1) return 7;
        bits<<data;
        if (!bits) return 8;
        mpz_class q=s.b+s.d,prod=s.b*s.d;
        std::cout<<"end "<<end<<" denominator-log2 "<<mpz_sizeinbase(q.get_mpz_t(),2)-1
                 <<" product-log2 "<<mpz_sizeinbase(prod.get_mpz_t(),2)-1<<std::endl;
    }
    bits<<"\n";
    write_cell(s,name+"-final.hex");
}

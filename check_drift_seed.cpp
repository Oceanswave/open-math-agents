// Verify strict interval overlaps from the depth-18 anchor to the five-million seed.
#include <gmpxx.h>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
struct Matrix {mpz_class a,b,c,d;};
Matrix product(const Matrix& x,const Matrix& y) {
    return {x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d};
}
Matrix matrix(std::string_view word) {
    if (word.size()>256) {
        auto cut=word.size()/2;
        return product(matrix(word.substr(0,cut)),matrix(word.substr(cut)));
    }
    Matrix x{1,0,0,1};
    for (char c:word) {
        if (c=='0') { x.b+=x.a; x.d+=x.c; }
        else if (c=='1') { x.a+=x.b; x.c+=x.d; }
        else throw std::runtime_error("invalid binary word");
    }
    return x;
}
int main(int argc,char**argv) {
    if (argc!=3) return 2;
    std::ifstream in(argv[1]), checkpoints(argv[2]);
    std::string word; in>>word;
    if (word.size()!=5000000) return 3;
    Matrix s{0,1,1,1};mpz_class j=0;
    size_t prev=0,n=0,hops=0;
    while (checkpoints>>n) {
        if (n<=prev || n>word.size()) return 4;
        auto piece=std::string_view(word).substr(prev,n-prev);
        j=(j<<(n-prev))+mpz_class(std::string(piece),2);
        if (prev) {
            if ((s.a<<n)<=j*s.c || ((j+1)*s.d)<=(s.b<<n)) return 5;
            ++hops;
        }
        s=product(s,matrix(piece));
        if (s.b*s.c-s.a*s.d!=1) return 6;
        if (!prev && !(n==18 && s.a==0x32d && s.c==0x78e && s.b==0x452 && s.d==0xa47)) return 7;
        prev=n;
    }
    if (!(n==5000000 && hops==123)) return 8;
    std::cout<<hops<<" jumps from depth 18 through "<<n<<"\n";
}


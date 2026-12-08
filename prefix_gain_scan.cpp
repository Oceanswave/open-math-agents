#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Small { unsigned long a, b, c, d; };

int main(int argc,char** argv) {
    if (argc != 2) return 2;
    std::array<Small,65536> matrix;
    for (unsigned word = 0; word < matrix.size(); ++word) {
        Small z{1,0,0,1};
        for (int k = 15; k >= 0; --k) {
            if ((word >> k) & 1) { z.a += z.c; z.b += z.d; }
            else { z.c += z.a; z.d += z.b; }
        }
        matrix[word] = z;
    }
    std::ifstream in(argv[1],std::ios::binary);
    if (!in) throw std::runtime_error("prefix missing");
    std::vector<char> buffer(1 << 20);
    mpz_class a=1,b=0,c=0,d=1,na,nb,nc,nd,g;
    unsigned count=0,word=0;
    std::uint64_t total=0,gain=0;
    while (in) {
        in.read(buffer.data(),buffer.size());
        for (std::streamsize j=0;j<in.gcount();++j) {
            auto digit=buffer[j];
            if (digit!='0' && digit!='1') throw std::runtime_error("invalid prefix digit");
            word=(word<<1)+(digit-'0');
            ++total;
            ++count;
            if (count%16) continue;
            const auto& z=matrix[word];
            na=z.a*a+z.b*c; nb=z.a*b+z.b*d;
            nc=z.c*a+z.d*c; nd=z.c*b+z.d*d;
            a.swap(na); b.swap(nb); c.swap(nc); d.swap(nd);
            word=0;
            if (count==1024) {
                if (a*d!=1+b*c) throw std::runtime_error("determinant failure");
                g=1+4*b*c;
                gain+=mpz_sizeinbase(g.get_mpz_t(),2)-1;
                a=1;b=0;c=0;d=1;count=0;
            }
        }
    }
    if (in.bad()) throw std::runtime_error("input read error");
    std::cout<<total<<" "<<total/1024<<" "<<count<<" "<<gain<<"\n";
}


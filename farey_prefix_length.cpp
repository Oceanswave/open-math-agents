#include <gmpxx.h>
#include <iostream>
int main() {
    mpz_class a,b,c,d;
    if (!(std::cin >> std::hex >> a >> b >> c >> d) || b*c-a*d!=1) return 1;
    mpz_class product=b*d;
    auto k=mpz_sizeinbase(product.get_mpz_t(),2)+3;
    mpz_class l=(a<<k)/b, r=(c<<k)/d, diff=l^r;
    if (diff==0) return 2;
    auto e=k-mpz_sizeinbase(diff.get_mpz_t(),2);
    if ((a<<e)/b!=(c<<e)/d || (a<<(e+1))/b+1!=(c<<(e+1))/d) return 3;
    std::cout<<e<<"\n";
}


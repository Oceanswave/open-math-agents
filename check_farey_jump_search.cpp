// Independent run-length replay of dyadic words and Stern-Brocot endpoint certificates.
#include <gmpxx.h>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

struct M {mpz_class x,y,z,w;};
M append(const M& first,const M& last) {
    return {last.x*first.x+last.y*first.z,last.x*first.y+last.y*first.w,
            last.z*first.x+last.w*first.z,last.z*first.y+last.w*first.w};
}
M replay(std::string_view word) {
    std::vector<std::optional<M>> stack;
    for (std::size_t offset=0; offset<word.size(); offset+=512) {
        const auto end=std::min(word.size(),offset+512);
        M m{1,0,0,1};
        for (auto at=offset;at<end;) {
            auto next=at+1;
            while(next<end && word[next]==word[at]) ++next;
            unsigned long k=next-at;
            if(word[at]=='0') {m.z+=k*m.x; m.w+=k*m.y;}
            else if(word[at]=='1') {m.x+=k*m.z; m.y+=k*m.w;}
            else throw std::runtime_error("invalid bit");
            at=next;
        }
        unsigned i=0;
        for (;i<stack.size() && stack[i];++i) {m=append(*stack[i],m);stack[i].reset();}
        if(i==stack.size()) stack.emplace_back();
        stack[i]=std::move(m);
    }
    M out{1,0,0,1};
    for(auto p=stack.rbegin();p!=stack.rend();++p) if(*p) out=append(out,**p);
    return out;
}
void demand(bool ok,const char* reason) {if(!ok) throw std::runtime_error(reason);}
unsigned long log2floor(const mpz_class& z) {return mpz_sizeinbase(z.get_mpz_t(),2)-1;}
int main(int argc,char**argv) {
    if(argc!=7) {std::cerr<<"seed-bits extension-bits jump-log final-cell output-prefix-file output-metrics\n";return 2;}
    std::string seed,tail;
    std::ifstream(argv[1])>>seed;std::ifstream(argv[2])>>tail;
    demand(seed.size()==5000000 && !tail.empty(),"seed / tail is missing");
    auto origin=replay(seed);
    mpz_class a=origin.y,b=origin.x+origin.y,c=origin.w,d=origin.z+origin.w;
    mpz_class j(seed,2);
    unsigned long n=seed.size();
    std::ifstream log(argv[3]);
    std::string label,labelq,labelp;unsigned long next,qs,ps,jumps=0;
    while(log>>label>>next>>labelq>>qs>>labelp>>ps) {
        demand(label=="end" && labelq=="denominator-log2" && labelp=="product-log2" && next>n && next<=seed.size()+tail.size(),"bad checkpoint");
        std::string part=tail.substr(n-seed.size(),next-n);
        mpz_class K=mpz_class(1)<<next;
        mpz_class h=(j<<(next-n))+mpz_class(part,2);
        mpz_class q=b+d, q2=q*q;
        demand(b*c-a*d==1 && b*d>6*K,"area / determinant");
        demand((K*a-h*b)*q2>K*b && ((h+1)*d-K*c)*q2>K*d,"strict dyadic margins");
        M m=replay(part);
        mpz_class A=m.x*a+m.y*c, B=m.x*b+m.y*d, C=m.z*a+m.w*c, D=m.z*b+m.w*d;
        a.swap(A);b.swap(B);c.swap(C);d.swap(D);j.swap(h);n=next;++jumps;
        demand(log2floor(b+d)==qs && log2floor(b*d)==ps,"checkpoint heights");
    }
    unsigned long storedN;mpz_class A,B,C,D,J;
    std::ifstream terminal(argv[4]);terminal>>storedN>>std::hex>>A>>B>>C>>D>>J;
    demand(n==seed.size()+tail.size() && terminal && n==storedN && a==A && b==B && c==C && d==D && j==J && b*c-a*d==1,"terminal mismatch");
    auto bits=log2floor(b*d)+2;
    mpz_class lo=(a<<bits)/b,up=(c<<bits)/d;
    mpz_class difference=lo^up; demand(difference>0,"precision too small");
    auto common=bits-log2floor(difference)-1;
    mpz_class K=mpz_class(1)<<common, I=(a*K)/b;
    demand(I*b<a*K && c*K<(I+1)*d && (c*(2*K))/d==(a*(2*K))/b+1,"prefix endpoints");
    std::string z=I.get_str(2);z.insert(0,common-z.size(),'0');
    demand(z.compare(0,seed.size(),seed)==0 && z.compare(seed.size(),tail.size(),tail)==0,"shared digits mismatch");
    std::ofstream chars(argv[5]);chars<<z;demand(bool(chars),"could not write prefix");
    auto productDepth=log2floor((b*d)/6);
    auto linearSteps=productDepth+1-n;
    auto linearDepth=log2floor((b*d+linearSteps*std::min(b,d)*std::min(b,d))/6);
    std::ofstream data(argv[6]);
    data<<n<<" "<<jumps<<" "<<common<<" "<<log2floor(b+d)<<" "<<productDepth<<" "<<linearDepth<<"\n";
    std::cout<<n<<" Farey steps, "<<jumps<<" certified jumps after five million, "<<common
             <<" shared binary digits, rational denominator exponent "<<log2floor(b+d)
             <<", signed area through "<<linearDepth<<"."<<std::endl;
}

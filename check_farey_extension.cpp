// Independent run-length replay of dyadic words and Stern-Brocot endpoint certificates.
#include <gmpxx.h>
#include <algorithm>
#include <array>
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
    if (argc!=7) {std::cerr<<"initial-hex extension-bits log final-hex output-prefix output-metrics\n";return 2;}
    std::ifstream seed(argv[1]),tail(argv[2],std::ios::binary),log(argv[3]);
    unsigned long n;
    mpz_class a,b,c,d,j;
    seed>>n>>std::hex>>a>>b>>c>>d>>j;
    demand(seed && b*c-a*d==1 && b>0 && d>0,"invalid initial cell");
    unsigned long next,qs,ps,jumps=0;
    std::string label,labelq,labelp;
    while(log>>label>>next>>labelq>>qs>>labelp>>ps) {
        demand(label=="end" && labelq=="denominator-log2" && labelp=="product-log2" && next>n,"bad checkpoint");
        std::string part(next-n,'0');
        tail.read(part.data(),static_cast<std::streamsize>(part.size()));
        demand(tail.gcount()==static_cast<std::streamsize>(part.size()),"truncated jump");
        mpz_class h=(j<<(next-n))+mpz_class(part,2);
        {mpz_class K=mpz_class(1)<<next, q2=(b+d)*(b+d);
         demand(b*d>6*K,"area");
         demand(((a<<next)-h*b)*q2>K*b && ((h+1)*d-(c<<next))*q2>K*d,"strict dyadic margins");}
        M m=replay(part);
        mpz_class A=m.x*a+m.y*c, B=m.x*b+m.y*d, C=m.z*a+m.w*c, D=m.z*b+m.w*d;
        a.swap(A);b.swap(B);c.swap(C);d.swap(D);j.swap(h);n=next;++jumps;
        demand(log2floor(b+d)==qs && log2floor(b*d)==ps && b*c-a*d==1,"heights or determinant");
        std::cout<<"verified "<<n<<std::endl;
    }
    demand(tail.get()=='\n' && tail.peek()==std::char_traits<char>::eof(),"bad tail ending");
    {unsigned long storedN;mpz_class A,B,C,D,J;
     std::ifstream terminal(argv[4]);terminal>>storedN>>std::hex>>A>>B>>C>>D>>J;
     demand(terminal && n==storedN && a==A && b==B && c==C && d==D && j==J,"terminal mismatch");}
    auto bits=log2floor(b*d)+2;
    mpz_class lo=(a<<bits)/b,up=(c<<bits)/d;
    mpz_class difference=lo^up; demand(difference>0,"precision too small");
    auto common=bits-log2floor(difference)-1;
    mpz_class I=lo>>(bits-common),K=mpz_class(1)<<common;
    demand(common>=n && (I>>(common-n))==j && I*b<(a<<common) && (c<<common)<(I+1)*d &&
      (c<<(common+1))/d==(a<<(common+1))/b+1,"common prefix");
    std::ofstream chars(argv[5],std::ios::binary);
    std::array<char,65536> buffer{};
    for(unsigned long start=0;start<common;start+=buffer.size()) {
        auto count=std::min<unsigned long>(buffer.size(),common-start);
        for(unsigned long i=0;i<count;++i)buffer[i]=mpz_tstbit(I.get_mpz_t(),common-1-start-i)?'1':'0';
        chars.write(buffer.data(),count);
    }
    chars.close();demand(bool(chars),"could not write common prefix");
    auto productDepth=log2floor((b*d)/6);
    auto linearSteps=productDepth+1-n;
    auto linearDepth=log2floor((b*d+linearSteps*std::min(b,d)*std::min(b,d))/6);
    std::ofstream data(argv[6]);
    data<<n<<" "<<jumps<<" "<<common<<" "<<log2floor(b+d)<<" "<<productDepth<<" "<<linearDepth<<"\n";
    std::cout<<n<<" Farey levels, "<<common<<" shared bits, "<<linearDepth<<" signed area depth."<<std::endl;
}

// Scan the signed Farey bisection using additions and comparisons only.
#include <gmpxx.h>
#include <algorithm>
#include <cstddef>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

struct Row {
    mpz_class b, d, left, right;
};

std::pair<Row, Row> children(const Row& s) {
    mpz_class g = (2*s.left+s.d)-(2*s.right+s.b);
    return {{s.b,s.b+s.d,2*s.left,-g},{s.b+s.d,s.d,g,2*s.right}};
}

bool live(const Row& s) { return s.left<=s.b && s.right<=s.d; }

unsigned extinction(Row row) {
    std::vector<Row> frontier;
    if (live(row)) frontier.push_back(std::move(row));
    unsigned depth=0;
    while (!frontier.empty()) {
        if (depth>=1024) throw std::runtime_error("sibling survived 1024 subdivisions");
        std::vector<Row> next;
        for (const auto& node:frontier) {
            auto sides=children(node);
            if (live(sides.first)) next.push_back(std::move(sides.first));
            if (live(sides.second)) next.push_back(std::move(sides.second));
        }
        frontier=std::move(next);
        ++depth;
    }
    return depth;
}

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    unsigned limit=std::stoul(argv[1]);
    std::ifstream input(argv[2]);
    std::string reference;
    if (!(input>>reference) || reference.size()<16 || reference.substr(0,16)!="0110101110011101") return 3;
    Row row{1237,697,607,302};
    mpz_class twice_left,twice_right,g,tmp;
    unsigned count=0,worst=0,last=0;
    for (unsigned n=16;n<limit;++n) {
        twice_left=2*row.left;
        twice_right=2*row.right;
        g=(twice_left+row.d)-(twice_right+row.b);
        bool right=g>0;
        if (n<reference.size() && reference[n]!=(right?'1':'0')) throw std::runtime_error("prefix differs at "+std::to_string(n));
        if (twice_left<=row.b && twice_right<=row.d) {
            Row off=right?Row{row.b,row.b+row.d,twice_left,-g}:Row{row.b+row.d,row.d,g,twice_right};
            unsigned killed=extinction(std::move(off));
            ++count;
            last=n;
            worst=std::max(worst,killed);
            std::cout<<"fork "<<n<<" discarded after "<<killed<<'\n'<<std::flush;
        }
        if (right) {
            row.b+=row.d;
            row.left.swap(g);
            row.right.swap(twice_right);
        } else {
            row.d+=row.b;
            row.right=-g;
            row.left.swap(twice_left);
        }
        if ((n+1)%250000==0) std::cout<<"checked "<<n+1<<" bits"<<std::endl;
    }
    std::cout<<"complete until depth "<<limit<<", forks "<<count<<", last "<<last
             <<", longest extinction delay "<<worst<<", matched reference bits "<<std::min<size_t>(limit,reference.size())<<std::endl;
}


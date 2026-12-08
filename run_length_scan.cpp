#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    std::ifstream input(argv[1], std::ios::binary);
    std::ifstream table(argv[2]);
    if (!input || !table) return 3;
    std::array<std::int64_t,65> weight{};
    for (auto &x : weight) if (!(table >> x)) return 4;
    std::array<char,1<<16> bytes{};
    std::array<std::int64_t,65> histogram{};
    char previous = 0;
    std::int64_t length = 0, bits = 0, runs = 0, total = 0, low = 0;
    std::int64_t lowest_at = 0, last_nonpositive = 0, longest = 0;
    while (input) {
        input.read(bytes.data(),bytes.size());
        for (std::streamsize i=0; i<input.gcount(); ++i) {
            char b=bytes[i];
            if (b=='\n' || b=='\r') continue;
            if (b!='0' && b!='1') return 5;
            if (b!=previous) {
                if (length) ++histogram[std::min<std::int64_t>(64,length)];
                length=0;
                ++runs;
                previous=b;
            }
            total-=weight[std::min<std::int64_t>(64,length)];
            ++length;
            total+=weight[std::min<std::int64_t>(64,length)];
            longest=std::max(longest,length);
            ++bits;
            auto gap=total-64*bits;
            if (gap<=0) last_nonpositive=bits;
            if (gap<low) {low=gap;lowest_at=bits;}
        }
    }
    if (!input.eof()) return 6;
    if (length) ++histogram[std::min<std::int64_t>(64,length)];
    std::cout<<bits<<' '<<runs<<' '<<total<<' '<<total-64*bits<<' '<<last_nonpositive<<' '<<low<<' '<<lowest_at<<' '<<longest<<'\n';
    for (int r=1;r<=64;++r) std::cout<<histogram[r]<<(r==64?'\n':' ');
}


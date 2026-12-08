#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1], std::ios::binary);
    if (!input) return 3;
    const std::array<unsigned, 8> equal_runs{2, 1, 0, 0, 0, 0, 0, 0};
    std::array<std::uint64_t, 8> counts{};
    std::array<char, 1 << 16> buffer{};
    std::uint64_t bits = 0, windows = 0, equal = 0, last_below = 0;
    std::uint64_t peak_total = 0, peak_starts = 1;
    unsigned code = 0;
    while (input) {
        input.read(buffer.data(), buffer.size());
        for (std::streamsize i = 0; i < input.gcount(); ++i) {
            const char ch = buffer[i];
            if (ch == '\n' || ch == '\r') continue;
            if (ch != '0' && ch != '1') return 4;
            code = ((code << 1) | (ch - '0')) & 15;
            if (++bits < 4) continue;
            const unsigned group = std::min(code, 15u - code);
            ++counts[group];
            ++windows;
            equal += equal_runs[group];
            if (21 * windows <= 50 * equal) last_below = windows;
            if (static_cast<unsigned __int128>(peak_total) * windows <
                static_cast<unsigned __int128>(equal) * peak_starts) {
                peak_total = equal;
                peak_starts = windows;
            }
        }
    }
    if (!input.eof()) return 5;
    std::cout << bits << ' ' << windows << ' ' << equal << ' ' << last_below << '\n';
    std::cout << peak_total << ' ' << peak_starts << '\n';
    for (std::size_t i = 0; i < counts.size(); ++i)
        std::cout << counts[i] << (i + 1 == counts.size() ? '\n' : ' ');
}


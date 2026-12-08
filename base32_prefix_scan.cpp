#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1], std::ios::binary);
    if (!input) throw std::runtime_error("could not read the prefix");
    std::vector<char> buffer(5 * 1024 * 1024);
    std::array<std::uint64_t, 32> counts{};
    std::uint64_t m = 0, minimum = 0, atMinimum = 32, lastRare = 0;
    unsigned partial = 0, digit = 0;
    while (input) {
        input.read(buffer.data(), buffer.size());
        for (std::streamsize j = 0; j < input.gcount(); ++j) {
            const auto c = buffer[j];
            if (c != '0' && c != '1') throw std::runtime_error("invalid digit");
            digit = 2 * digit + static_cast<unsigned>(c - '0');
            if (++partial != 5) continue;
            if (counts[digit]++ == minimum && --atMinimum == 0) {
                ++minimum;
                atMinimum = std::count(counts.begin(), counts.end(), minimum);
            }
            ++m;
            if (161 * minimum < 5 * m) lastRare = m;
            partial = digit = 0;
        }
    }
    if (input.bad() || partial != 0) throw std::runtime_error("incomplete input");
    std::cout << "groups " << m << "\nlast rare prefix " << lastRare << "\ncounts";
    for (auto v : counts) std::cout << ' ' << v;
    std::cout << "\nminimum " << minimum << "\n161 times minimum " << 161*minimum << '\n';
}


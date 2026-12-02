#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>

struct PrimeTable {
    unsigned p;
    std::vector<unsigned short> powers;
    std::vector<bool> square;

    explicit PrimeTable(unsigned prime) : p(prime), powers(p * (p - 1)), square(p) {
        for (unsigned x = 0; x < p; ++x) {
            square[x * x % p] = true;
            unsigned v = x;
            for (unsigned k = 0; k < p - 1; ++k) {
                powers[x * (p - 1) + k] = static_cast<unsigned short>(v);
                v = v * x % p;
            }
        }
    }

    bool excludes(unsigned x, unsigned y) const {
        const unsigned u = powers[(x % p) * (p - 1) + (y - 1) % (p - 1)];
        const unsigned v = powers[(y % p) * (p - 1) + (x - 1) % (p - 1)];
        return !square[(u + v) % p];
    }
};

bool is_prime(unsigned n) {
    for (unsigned i = 2; i * i <= n; ++i)
        if (n % i == 0) return false;
    return n >= 2;
}

enum class Domain { odd_fixed, even_pair, even_square_fixed };
struct Task { Domain domain; unsigned y; };
struct Census {
    std::array<std::uint64_t, 3> total{}, ruled_out{};
    std::uint64_t exceptions = 0, unresolved = 0;
};

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: leyland_squares maximum_fixed_input threads\n";
        return 2;
    }
    char *end_limit = nullptr, *end_jobs = nullptr;
    long long limit_arg = std::strtoll(argv[1], &end_limit, 10);
    long jobs_arg = std::strtol(argv[2], &end_jobs, 10);
    if (*end_limit || *end_jobs || limit_arg < 3 || limit_arg > 1000000 ||
        jobs_arg < 1 || jobs_arg > 128) return 2;
    unsigned limit = static_cast<unsigned>(limit_arg);
    std::vector<PrimeTable> tables;
    for (unsigned p = 3; p <= 509; p += 2)
        if (is_prime(p)) tables.emplace_back(p);

    // With positive exponents, divisibility by p and the exponent modulo p-1
    // determine a power modulo p. The first three primes share period 420.
    constexpr unsigned period = 420;
    std::array<std::array<bool, period>, period> early{};
    for (unsigned y = 1; y <= period; ++y)
        for (unsigned x = 1; x <= period; ++x)
            early[y % period][x % period] = tables[0].excludes(x, y) ||
                tables[1].excludes(x, y) || tables[2].excludes(x, y);

    std::vector<Task> tasks;
    for (unsigned y = 3; y <= limit; y += 2) tasks.push_back({Domain::odd_fixed, y});
    for (unsigned y = 2; y <= limit; y += 2) tasks.push_back({Domain::even_pair, y});
    for (unsigned r = 2; r * r <= limit; r += 2) tasks.push_back({Domain::even_square_fixed, r*r});

    std::atomic<std::size_t> next{0};
    std::mutex output;
    std::vector<Census> records(static_cast<std::size_t>(jobs_arg));
    auto worker = [&](unsigned id) {
        Census& counts = records[id];
        for (;;) {
            auto index = next.fetch_add(1);
            if (index >= tasks.size()) return;
            const auto [domain, y] = tasks[index];
            unsigned d = static_cast<unsigned>(domain);
            unsigned first = domain == Domain::even_pair ? y : (domain == Domain::odd_fixed ? 2 : 3);
            const auto& row = early[y % period];
            for (unsigned x = first; x < 4*y; x += 2) {
                ++counts.total[d];
                if (row[x % period]) { ++counts.ruled_out[d]; continue; }
                auto witness = std::find_if(tables.begin()+3, tables.end(),
                    [&](const PrimeTable& t) { return t.excludes(x, y); });
                if (witness != tables.end()) { ++counts.ruled_out[d]; continue; }
                if (x == 6 && y == 2) { ++counts.exceptions; continue; }
                ++counts.unresolved;
                std::lock_guard<std::mutex> guard(output);
                std::cout << "No prime witness for " << x << " " << y << "\n";
            }
        }
    };
    std::vector<std::thread> threads;
    for (unsigned i = 0; i < records.size(); ++i) threads.emplace_back(worker, i);
    for (auto& t : threads) t.join();
    Census result;
    for (const auto& r : records) {
        for (unsigned i = 0; i < 3; ++i) {
            result.total[i] += r.total[i];
            result.ruled_out[i] += r.ruled_out[i];
        }
        result.exceptions += r.exceptions;
        result.unresolved += r.unresolved;
    }
    std::cout << "Fixed inputs through " << limit << "\n";
    const char* domains[] = {"odd fixed, even variable", "two even, smaller fixed", "even square fixed, odd variable"};
    for (unsigned d = 0; d < 3; ++d)
        std::cout << domains[d] << ": " << result.total[d] << " checked, "
                  << result.ruled_out[d] << " modular obstructions\n";
    std::cout << "Known square (6,2): " << result.exceptions << "; unresolved: " << result.unresolved << "\n";
    return result.unresolved == 0 && result.exceptions == 1 ? 0 : 1;
}

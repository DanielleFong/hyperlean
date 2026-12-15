// Build byte-offset tables for the pinned, compact, key-sorted exports.
// Each expression, name and universe uses its own dense ID space.
#include <cstdint>
#include <string>
#include <fstream>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    std::ifstream input(argv[1]);
    input.exceptions(std::ios::badbit);
    if (!input) return 1;
    std::vector<uint64_t> exprs, names{0}, levels{0}, decls;
    uint64_t offset = 0;
    std::string line;
    while (std::getline(input, line)) {
        if (line.find("{\"in\":") == 0) names.push_back(offset);
        else if (line.find("{\"il\":") == 0 || line.find("{\"imax\":") == 0)
            levels.push_back(offset);
        else if (line.find("{\"app\":") == 0 || line.find("\"ie\":") != std::string::npos)
            exprs.push_back(offset);
        else if (offset) decls.push_back(offset);
        offset += line.size() + 1;
    }
    std::ofstream out(argv[2], std::ios::binary);
    out.exceptions(std::ios::failbit | std::ios::badbit);
    for (const auto *table : {&decls, &names, &levels, &exprs}) {
        uint64_t count = table->size();
        out.write(reinterpret_cast<const char *>(&count), sizeof(count));
        out.write(reinterpret_cast<const char *>(table->data()), count * sizeof(count));
    }
    out.close();
}

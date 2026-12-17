// Matches bald_pe_msvc_ltcg::manifest. All input names refer to numbered
// files in the driver's private directory. Never interpret a symbol as a path.
#pragma once
#include <unordered_map>
#include <unordered_set>

struct Unit {
    bool ir, eager, code_import;
    bool selected = false;
    std::wstring path;
    DWORD input, offset, size;
    std::vector<Bytes> defines, references, alternates;
    std::vector<std::pair<Bytes, DWORD>> weak;
};

struct Inputs {
    WORD machine;
    bool dll, gc, incremental;
    Unit command{};
    std::vector<Unit> units;
    std::vector<Bytes> roots;

    explicit Inputs(std::istream &in) {
        char magic[4];
        in.read(magic, sizeof(magic));
        require(in.good() && !memcmp(magic, "BC25", 4), "invalid input manifest");
        in.read(reinterpret_cast<char *>(&machine), sizeof(machine));
        dll = in.get() != 0;
        int flags = in.get();
        require(flags >= 0 && flags <= 3, "invalid compilation flags");
        gc = (flags & 1) != 0;
        incremental = (flags & 2) != 0;
        while (true) {
            int tag = in.get();
            require(in.good(), "truncated input manifest");
            if (tag == '!')
                break;
            if (tag == 'D' || tag == 'R' || tag == 'W' || tag == 'A' || tag == 'I') {
                Bytes name;
                std::getline(in, name, '\0');
                require(in.good() && !name.empty(), "invalid input symbol");
                Unit &owner = units.empty() ? command : units.back();
                if (tag == 'W') {
                    int search = in.get();
                    require(search >= 1 && search <= 4, "invalid weak search");
                    owner.weak.emplace_back(std::move(name), search);
                } else if (tag == 'A')
                    owner.alternates.push_back(std::move(name));
                else if (tag == 'D')
                    owner.defines.push_back(std::move(name));
                else if (tag == 'R' && units.empty())
                    roots.push_back(std::move(name));
                else
                    owner.references.push_back(std::move(name));
                continue;
            }
            require(tag == 'G' || tag == 'N' || tag == 'M', "invalid input record");
            Unit &unit = units.emplace_back();
            unit.ir = tag == 'G';
            unit.code_import = tag == 'M';
            unit.eager = in.get() != 0;
            DWORD fields[3];
            in.read(reinterpret_cast<char *>(fields), sizeof(fields));
            require(in.good(), "truncated input record");
            unit.input = fields[0];
            unit.offset = fields[1];
            unit.size = fields[2];
            if (unit.ir)
                unit.path = std::to_wstring(fields[0]) + (unit.offset ? L".lib" : L".obj");
        }
    }
};

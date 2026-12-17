// Discover /GL archive members before code generation. Bald still resolves
// relocations and checks conflicting defaults in the final native graph.
#pragma once

struct Selection {
    const bool legacy_weak;
    explicit Selection(bool legacy) : legacy_weak(legacy) {}

    struct Weak {
        DWORD search;
        bool earlier_reference;
        Bytes ir_default;

        bool search_library(bool legacy, bool strong) const {
            // Before LINK 14.36 a strong reference after a NOLIBRARY
            // declaration also opened the archive search.
            return search == IMAGE_WEAK_EXTERN_SEARCH_LIBRARY ||
                   (legacy && strong && search == IMAGE_WEAK_EXTERN_SEARCH_NOLIBRARY) ||
                   (earlier_reference && search != IMAGE_WEAK_EXTERN_SEARCH_ALIAS);
        }
    };

    std::unordered_set<Bytes> defined, external;
    std::unordered_map<Bytes, Unit *> index;
    std::unordered_map<Bytes, Weak> weak;
    std::unordered_map<Bytes, Bytes> alternates;
    std::vector<Unit *> forced;

    // Keep one copy of each name. Rehashing an unordered_map preserves
    // pointers to its entries. Only independent references enable another
    // /alternatename, not a name seen solely as the target of one.
    using Requests = std::unordered_map<Bytes, bool>;
    using Request = const Requests::value_type *;
    Requests requested;
    std::vector<Request> needed, pending;
    size_t next = 0, deferred = 0;

    void reference(const Bytes &name, bool native, bool strong = true) {
        if (native)
            external.insert(name);
        auto [it, added] = requested.try_emplace(name, strong);
        if (added) {
            needed.push_back(&*it);
        } else if (strong && !it->second) {
            it->second = true;
            if (alternates.count(name))
                pending.push_back(&*it);
        }
    }

    void alternate(const Bytes &mapping) {
        auto split = mapping.find('=');
        require(split != Bytes::npos && split && split + 1 < mapping.size(), "invalid /alternatename");
        auto [it, added] = alternates.try_emplace(mapping.substr(0, split), mapping, split + 1);
        require(added || mapping.compare(split + 1, Bytes::npos, it->second) == 0, "conflicting /alternatename");
        // A member selected later may supply a rule for an earlier reference.
        if (added) {
            auto request = requested.find(it->first);
            if (request != requested.end())
                pending.push_back(&*request);
        }
    }

    void weak_reference(const Bytes &name, DWORD search, Bytes target = {}) {
        // Match Bald's MSVC weak-default ordering. Only SEARCH_ALIAS can
        // replace an anti-dependency. A later SEARCH_LIBRARY cannot turn
        // a previous alias or no-library record into an archive request.
        external.insert(name);
        auto [it, added] = weak.try_emplace(name, Weak{search, false, std::move(target)});
        if (!added) {
            if (it->second.search == IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY &&
                search == IMAGE_WEAK_EXTERN_SEARCH_ALIAS)
                it->second = Weak{search, false, {}};
            return;
        }
        auto prior = requested.find(name);
        it->second.earlier_reference = prior != requested.end() && prior->second;
        if (search == IMAGE_WEAK_EXTERN_SEARCH_LIBRARY)
            reference(name, false, false);
    }

    void native(const Unit &unit) {
        for (const auto &[name, search] : unit.weak)
            weak_reference(name, search);
        for (const auto &mapping : unit.alternates)
            alternate(mapping);
        for (const auto &name : unit.references)
            reference(name, true);
    }

    // C2 supplies the original .drectve bytes. Only these two options
    // introduce unconditional or fallback references here. Forward the
    // complete unmodified directives for Bald's normal option parser.
    void directives(const Bytes &text) {
        Bytes token;
        bool quoted = false;
        for (size_t i = 0; i <= text.size(); ++i) {
            char ch = text[i];
            if (ch == '"') {
                quoted = !quoted;
            } else if (ch && (quoted || !isspace(static_cast<unsigned char>(ch)))) {
                token += ch;
            } else {
                if (!token.empty() && (token[0] == '/' || token[0] == '-')) {
                    if (!_strnicmp(token.c_str() + 1, "alternatename:", 14))
                        alternate(token.substr(15));
                    else if (!_strnicmp(token.c_str() + 1, "include:", 8))
                        reference(token.substr(9), true);
                }
                token.clear();
            }
        }
    }

    static bool anti_slot(const Bytes &name, const Weak &policy) {
        return policy.search == IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY && name.compare(0, 6, "__imp_") == 0;
    }

    // Drain primary requests before fallbacks. A newly extracted member
    // may introduce more of either. No repeated scans of all symbols.
    Unit *next_member() {
        for (;;) {
            while (next < needed.size()) {
                auto request = needed[next++];
                const auto &name = request->first;
                if (defined.count(name))
                    continue;
                auto policy = weak.find(name);
                if (policy == weak.end() || policy->second.search_library(legacy_weak, request->second)) {
                    auto found = index.find(name);
                    if (found != index.end() && !found->second->selected) {
                        if (policy != weak.end() && !found->second->ir) {
                            // A prior slot reference keeps its import search
                            // even when the fallback also pulls in local IR.
                            if (found->second->code_import && anti_slot(name, policy->second)) {
                                Bytes base = name.substr(6);
                                auto local = index.find(base);
                                if (local != index.end() && local->second->ir && !local->second->selected &&
                                    requested.count(base) && !defined.count(base)) {
                                    --next;
                                    return local->second;
                                }
                            }
                            forced.push_back(found->second);
                        }
                        return found->second;
                    }
                } else if (policy->second.search == IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY &&
                           request->second && name.compare(0, 6, "__imp_") != 0) {
                    // A reference arriving after an anti-dependency can
                    // use an import thunk, but cannot extract an ordinary
                    // archive definition of the function.
                    auto found = index.find("__imp_" + name);
                    if (found != index.end() && found->second->code_import && !found->second->selected) {
                        forced.push_back(found->second);
                        return found->second;
                    }
                }
                if ((policy != weak.end() && !policy->second.ir_default.empty()) ||
                    (!alternates.empty() && alternates.count(name)))
                    pending.push_back(request);
            }
            if (deferred == pending.size())
                return nullptr;
            const auto &[name, strong] = *pending[deferred++];
            if (defined.count(name))
                continue;
            auto policy = weak.find(name);
            if (policy != weak.end() && !policy->second.ir_default.empty()) {
                reference(policy->second.ir_default, true);
            } else if (strong && (policy == weak.end() || policy->second.search != IMAGE_WEAK_EXTERN_SEARCH_ALIAS)) {
                auto found = alternates.find(name);
                if (found != alternates.end())
                    reference(found->second, true, false);
            }
        }
    }

    // Native default libraries are resolved later. Report names which
    // must acquire a real definition there, rather than binding them to
    // a weak-only default or a transitive /alternatename in the final link.
    void write_selection() const {
        std::vector<const Bytes *> required;
        for (const auto &[name, policy] : weak) {
            if (policy.search == IMAGE_WEAK_EXTERN_SEARCH_ALIAS || !policy.ir_default.empty() ||
                (anti_slot(name, policy) && (!policy.earlier_reference || defined.count(name.substr(6)))))
                continue;
            auto it = requested.find(name);
            if (it != requested.end() && it->second && !defined.count(name) && !alternates.count(name))
                required.push_back(&name);
        }
        for (const auto &[name, target] : alternates) {
            auto from = requested.find(name);
            if (from == requested.end() || !from->second || defined.count(name) || weak.count(name))
                continue;
            auto to = requested.find(target);
            if (to != requested.end() && !to->second && alternates.count(target) &&
                !defined.count(target) && !weak.count(target))
                required.push_back(&name);
        }

        // No extra file or second walk over all units on ordinary links.
        if (forced.empty() && required.empty())
            return;
        std::ofstream out("selected.c2", std::ios::binary);
        for (auto *unit : forced) {
            DWORD member[] = {unit->input, unit->offset};
            out.write(reinterpret_cast<const char *>(member), sizeof(member));
        }
        for (auto *name : required) {
            // A default import library can be discovered only by Bald.
            auto policy = weak.find(*name);
            bool thunk = policy != weak.end() && policy->second.search == IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY &&
                         !anti_slot(*name, policy->second);
            DWORD header[] = {thunk ? UINT32_MAX - 1 : UINT32_MAX, size32(*name)};
            out.write(reinterpret_cast<const char *>(header), sizeof(header));
            out.write(name->data(), name->size());
        }
        out.close();
        require(out.good(), "failed to write selected.c2");
    }
};

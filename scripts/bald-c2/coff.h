// Serialize the native object returned by C2. Preserve section and symbol
// indices, including auxiliary records, because relocations and the IPDB
// refer to them. No incremental-link state is reused by the next build.
#pragma once

using Bytes = std::string;

static DWORD size32(const Bytes &b) {
    require(b.size() <= UINT32_MAX, "COFF output over 4 GiB");
    return static_cast<DWORD>(b.size());
}

static DWORD append(Bytes &out, const Bytes &data) {
    DWORD pos = size32(out);
    out += data;
    return pos;
}

template<class Symbol>
static void write_name(Symbol &symbol, const Bytes &name, Bytes &strings) {
    if (name.size() <= IMAGE_SIZEOF_SHORT_NAME) {
        memcpy(symbol.N.ShortName, name.data(), name.size());
    } else {
        symbol.N.Name.Long = append(strings, name);
        strings.push_back(0);
    }
}

// Both auxiliary formats have the same first 18 bytes. The extended
// form pads each record to 20 and splits associative section IDs over
// Number and HighNumber. Weak fallback indices are DWORDs in both.
static IMAGE_AUX_SYMBOL_EX auxiliary(Interface *symbol, DWORD index, BYTE storage,
                                     const std::vector<IMAGE_SECTION_HEADER> &sections) {
    Interface *items = symbol->get(12);
    Interface *aux = items->next();
    require(aux != nullptr, "missing auxiliary symbol");
    IMAGE_AUX_SYMBOL_EX result{};
    if (storage == IMAGE_SYM_CLASS_STATIC && index && index <= sections.size()) {
        auto &section = sections[index - 1];
        result.Section.Length = section.SizeOfRawData;
        result.Section.NumberOfRelocations = section.NumberOfRelocations;
        result.Section.CheckSum = aux->value(8);
        DWORD associated = aux->value(9);
        result.Section.Number = static_cast<SHORT>(associated);
        result.Section.HighNumber = static_cast<SHORT>(associated >> 16);
        result.Section.Selection = static_cast<BYTE>(aux->value(10));
        require(result.Section.Selection != IMAGE_COMDAT_SELECT_ASSOCIATIVE ||
                (associated && associated <= sections.size()),
                "invalid associative COMDAT");
    } else if (storage == IMAGE_SYM_CLASS_WEAK_EXTERNAL) {
        result.Sym.WeakDefaultSymIndex = aux->value(11);
        result.Sym.WeakSearchType = aux->value(14);
    } else {
        fail("unsupported auxiliary symbol class");
    }
    aux->release();
    items->release();
    return result;
}

template<class Symbol>
static void write_symbols(Interface *image, DWORD total, const std::vector<IMAGE_SECTION_HEADER> &sections,
                          Bytes &bytes, Bytes &strings) {
    Interface *table = image->get(13);
    for (DWORD i = 0; i < total;) {
        Interface *symbol = nullptr;
        table->call(4, i, &symbol);
        Symbol rec{};
        Bytes name = symbol->buffer(8);
        name.resize(strnlen(name.data(), name.size()));
        write_name(rec, name, strings);
        rec.Type = static_cast<WORD>(symbol->value(10));
        rec.StorageClass = static_cast<BYTE>(symbol->value(6));
        rec.Value = symbol->value(11);
        DWORD section = symbol->value(4);
        require(section <= sections.size() || section == DWORD(-1) || section == DWORD(-2),
                "invalid COFF symbol section");
        rec.SectionNumber = static_cast<decltype(rec.SectionNumber)>(section);
        DWORD aux = symbol->value(3);
        require(aux <= 1 && i + aux < total, "unsupported auxiliary count");
        rec.NumberOfAuxSymbols = static_cast<BYTE>(aux);
        bytes.append(reinterpret_cast<const char *>(&rec), sizeof(rec));
        if (aux) {
            auto extra = auxiliary(symbol, section, rec.StorageClass, sections);
            bytes.append(reinterpret_cast<const char *>(&extra), sizeof(Symbol));
        }
        i += 1 + aux;
        symbol->release();
    }
    table->release();
}

static Bytes coff(Interface *image, WORD machine, const Bytes &directives) {
    DWORD count = image->value(4);
    DWORD symbols = image->value(7);
    bool big = count > 0xfeff;
    size_t header_size = big ? sizeof(ANON_OBJECT_HEADER_BIGOBJ) : sizeof(IMAGE_FILE_HEADER);
    require(count <= (UINT32_MAX - header_size) / sizeof(IMAGE_SECTION_HEADER), "too many COFF sections");
    std::vector<IMAGE_SECTION_HEADER> sections(count);
    Bytes bytes(header_size + count * sizeof(IMAGE_SECTION_HEADER), 0);
    Bytes strings(4, 0);
    bool added = false;
    for (DWORD i = 0; i < count; ++i) {
        auto &section = sections[i];
        Interface *s = nullptr;
        image->call(10, i + 1, &s);
        Bytes name = s->buffer(14);
        name.resize(strnlen(name.data(), name.size()));
        require(name.size() <= 8, "unsupported long COFF section name");
        memcpy(section.Name, name.data(), name.size());
        section.Characteristics = s->value(4);
        section.SizeOfRawData = s->value(3);
        if (!(section.Characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA)) {
            DWORD start = size32(bytes);
            if (section.SizeOfRawData)
                s->append_buffer(9, bytes);
            require(bytes.size() - start == section.SizeOfRawData, "unexpected section size");
            if (!added && name == ".drectve") {
                bytes += directives;
                section.SizeOfRawData = size32(bytes) - start;
                added = true;
            }
            if (section.SizeOfRawData)
                section.PointerToRawData = start;
        }
        DWORD relocations = s->value(6);
        if (relocations) {
            section.PointerToRelocations = size32(bytes);
            s->append_buffer(12, bytes);
            require(bytes.size() - section.PointerToRelocations == size_t(relocations) * sizeof(IMAGE_RELOCATION),
                    "invalid relocations");
            section.NumberOfRelocations = static_cast<WORD>((std::min)(relocations, 65535ul));
        }
        s->release();
    }
    require(added || directives.empty(), "missing directive section");
    if (count)
        memcpy(bytes.data() + header_size, sections.data(), count * sizeof(IMAGE_SECTION_HEADER));
    if (big) {
        ANON_OBJECT_HEADER_BIGOBJ header{};
        header.Sig2 = 0xffff;
        header.Version = 2;
        header.Machine = machine;
        header.ClassID = {0xd1baa1c7, 0xbaee, 0x4ba9, {0xaf,0x20,0xfa,0xf6,0x6a,0xa4,0xdc,0xb8}};
        header.NumberOfSections = count;
        header.PointerToSymbolTable = size32(bytes);
        header.NumberOfSymbols = symbols;
        memcpy(bytes.data(), &header, sizeof(header));
        write_symbols<IMAGE_SYMBOL_EX>(image, symbols, sections, bytes, strings);
    } else {
        IMAGE_FILE_HEADER header{};
        header.Machine = machine;
        header.NumberOfSections = static_cast<WORD>(count);
        header.PointerToSymbolTable = size32(bytes);
        header.NumberOfSymbols = symbols;
        memcpy(bytes.data(), &header, sizeof(header));
        write_symbols<IMAGE_SYMBOL>(image, symbols, sections, bytes, strings);
    }
    DWORD size = size32(strings);
    memcpy(strings.data(), &size, sizeof(size));
    bytes += strings;
    size32(bytes);
    return bytes;
}

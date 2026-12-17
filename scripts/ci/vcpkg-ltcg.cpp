// One consumer of all the archives in scripts/msvc_ltcg_vcpkg.py.
#define YAML_DECLARE_STATIC
#define XML_STATIC
#define PNG_STATIC
#include <brotli/decode.h>
#include <brotli/encode.h>
#include <bzlib.h>
#include <cjson/cJSON.h>
#include <expat.h>
#include <fmt/format.h>
#include <ogg/ogg.h>
#include <png.h>
#include <yaml.h>
#include <lz4.h>
#include <pugixml.hpp>
#include <tinyxml2.h>
#include <xxhash.h>
#include <zlib.h>
#include <zstd.h>
#include <cstdio>
#include <cstring>

int main() {
    if (BrotliDecoderVersion() != BrotliEncoderVersion() || !BrotliEncoderVersion()) return 1;
    if (!BZ2_bzlibVersion()[0] || !XML_ExpatVersion()[0] || !yaml_get_version_string()[0]) return 2;
    if (png_access_version_number() != PNG_LIBPNG_VER || std::strcmp(zlibVersion(), ZLIB_VERSION)) return 3;
    if (LZ4_versionNumber() != LZ4_VERSION_NUMBER || ZSTD_versionNumber() != ZSTD_VERSION_NUMBER) return 4;
    if (XXH32("abc", 3, 0) != 0x32d153ffU) return 5;
    oggpack_buffer bits;
    oggpack_writeinit(&bits);
    oggpack_write(&bits, 42, 6);
    const bool packed = oggpack_bits(&bits) == 6 && oggpack_get_buffer(&bits)[0] == 42;
    oggpack_writeclear(&bits);
    if (!packed) return 6;
    pugi::xml_document first;
    tinyxml2::XMLDocument second;
    const auto xml = fmt::format("<answer>{}</answer>", 42);
    if (!first.load_string(xml.c_str()) || second.Parse(xml.c_str()) != tinyxml2::XML_SUCCESS) return 7;
    if (first.child("answer").text().as_int() != 42 || second.RootElement()->IntText() != 42) return 8;
    auto* item = cJSON_Parse("42");
    const bool valid = cJSON_IsNumber(item) && cJSON_GetNumberValue(item) == 42;
    cJSON_Delete(item);
    if (!valid) return 9;
    std::puts("verified");
}

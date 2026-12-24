#include <iostream>
#include <unicode/brkiter.h>
#include <unicode/numfmt.h>
#include <unicode/unistr.h>
int main() {
    UErrorCode e = U_ZERO_ERROR;
    icu::UnicodeString out;
    std::unique_ptr<icu::NumberFormat> f(icu::NumberFormat::createInstance("de", e));
    if (U_FAILURE(e)) return 1;
    f->format(1234567.5, out);
    std::string s;
    out.append(icu::UnicodeString::fromUTF8(" stra\u00dfe").toUpper()).toUTF8String(s);
    std::cout << s << '\n';
}

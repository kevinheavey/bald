#include <boost/archive/text_iarchive.hpp>
#include <boost/archive/text_oarchive.hpp>
#include <boost/serialization/export.hpp>
#include <boost/serialization/unique_ptr.hpp>
#include <iostream>
#include <sstream>
struct Base { virtual ~Base() = default; virtual int n() const = 0; template <class A> void serialize(A &, unsigned) {} };
struct Derived : Base {
    int v = 0;
    int n() const override { return v; }
    template <class A> void serialize(A &a, unsigned) { a &boost::serialization::base_object<Base>(*this) & v; }
};
BOOST_SERIALIZATION_ASSUME_ABSTRACT(Base)
BOOST_CLASS_EXPORT(Derived)
int main() {
    std::stringstream s;
    auto d = std::make_unique<Derived>();
    d->v = 42;
    { std::unique_ptr<Base> b = std::move(d); boost::archive::text_oarchive(s) << b; }
    std::unique_ptr<Base> back;
    boost::archive::text_iarchive(s) >> back;
    std::cout << back->n() << '\n';
    try {
        std::stringstream bad("junk");
        boost::archive::text_iarchive a(bad);
    } catch (const boost::archive::archive_exception &e) {
        std::cout << e.what() << '\n';
        return back->n() != 42;
    }
    return 1;
}

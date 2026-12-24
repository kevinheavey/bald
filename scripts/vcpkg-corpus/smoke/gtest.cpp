#ifdef _DLL
#define GTEST_LINKED_AS_SHARED_LIBRARY 1
#endif
#include <gtest/gtest.h>
#include <stdexcept>
struct P : testing::TestWithParam<int> {};
TEST_P(P, Even) { EXPECT_EQ(GetParam() % 2, 0); }
INSTANTIATE_TEST_SUITE_P(A, P, testing::Values(2, 4));
TEST(B, Throws) { EXPECT_THROW(throw std::runtime_error("x"), std::runtime_error); }
int main(int argc, char **argv) {
    testing::GTEST_FLAG(print_time) = false;
    testing::InitGoogleTest(&argc, argv);
    return RUN_ALL_TESTS();
}

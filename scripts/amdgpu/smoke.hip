// Compile with the HIP driver as in clanker-docs/amdgpu.md.
// Exit 77 means the runtime found no GPU.
#include <hip/hip_runtime.h>
#include <cstdio>

__device__ int bias;

__global__ void transform(int *values, unsigned count) {
    unsigned lane = blockIdx.x * blockDim.x + threadIdx.x;
    if (lane < count) {
        values[lane] = 3 * values[lane] + bias;
    }
}

#define HIP_CHECK(call) \
    do { \
        hipError_t error = (call); \
        if (error != hipSuccess) { \
            std::fprintf(stderr, "%s failed (%s)\n", #call, hipGetErrorString(error)); \
            return 1; \
        } \
    } while (false)

int main() {
    int devices = 0;
    hipError_t status = hipGetDeviceCount(&devices);
    if (status == hipErrorNoDevice || (status == hipSuccess && devices == 0)) {
        std::puts("Skipping HIP test because no GPU is visible");
        return 77;
    }
    HIP_CHECK(status);
    constexpr unsigned count = 1027;
    constexpr unsigned threads = 128;
    int values[count];
    int *data = nullptr;
    int offset = 17;
    for (unsigned i = 0; i < count; ++i) {
        values[i] = static_cast<int>(i) - 500;
    }
    HIP_CHECK(hipMalloc(&data, sizeof(values)));
    HIP_CHECK(hipMemcpy(data, values, sizeof(values), hipMemcpyHostToDevice));
    HIP_CHECK(hipMemcpyToSymbol(HIP_SYMBOL(bias), &offset, sizeof(offset)));
    transform<<<(count + threads - 1) / threads, threads>>>(data, count);
    HIP_CHECK(hipGetLastError());
    HIP_CHECK(hipDeviceSynchronize());
    HIP_CHECK(hipMemcpy(values, data, sizeof(values), hipMemcpyDeviceToHost));
    HIP_CHECK(hipFree(data));
    for (unsigned i = 0; i < count; ++i) {
        int expected = 3 * (static_cast<int>(i) - 500) + offset;
        if (values[i] != expected) {
            std::fprintf(stderr, "Element %u was %d, expected %d\n", i, values[i], expected);
            return 1;
        }
    }
    std::printf("HIP checked %u values\n", count);
}

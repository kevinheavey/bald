#include <hdf5.h>
#include <stdio.h>
int main(void) {
    hsize_t n = 100;
    int in[100], out[100];
    for (int i = 0; i < 100; i++) in[i] = i * i;
    hid_t f = H5Fcreate("a.h5", H5F_ACC_TRUNC, H5P_DEFAULT, H5P_DEFAULT), s = H5Screate_simple(1, &n, NULL);
    hid_t d = H5Dcreate2(f, "d", H5T_NATIVE_INT, s, H5P_DEFAULT, H5P_DEFAULT, H5P_DEFAULT);
    H5Dwrite(d, H5T_NATIVE_INT, H5S_ALL, H5S_ALL, H5P_DEFAULT, in);
    H5Dread(d, H5T_NATIVE_INT, H5S_ALL, H5S_ALL, H5P_DEFAULT, out);
    H5Dclose(d);
    H5Sclose(s);
    printf("%d\n", out[99]);
    return H5Fclose(f) < 0 || out[99] != 9801;
}

/* Errors leave by longjmp out of the DLL. */
#include <png.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    png_image image = {.version = PNG_IMAGE_VERSION, .width = 40, .height = 30, .format = PNG_FORMAT_RGB};
    unsigned char in[3600], file[8000], out[3600];
    png_alloc_size_t size = sizeof file;
    for (int i = 0; i < 3600; i++) in[i] = (unsigned char)(i * 7);
    if (!png_image_write_to_memory(&image, file, &size, 0, in, 0, NULL)) return 1;
    png_image back = {.version = PNG_IMAGE_VERSION};
    if (!png_image_begin_read_from_memory(&back, file, size)) return 2;
    back.format = PNG_FORMAT_RGB;
    if (!png_image_finish_read(&back, NULL, out, 0, NULL)) return 3;
    for (int i = 0; i < 3600; i++) if (in[i] != out[i]) return 4;
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    if (setjmp(png_jmpbuf(p))) {
        printf("%s %zu\n", png_get_libpng_ver(NULL), (size_t)size);
        return 0;
    }
    png_error(p, "on purpose");
}

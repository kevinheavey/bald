#include <openssl/evp.h>
#include <openssl/ssl.h>
#include <stdio.h>
int main(void) {
    unsigned char md[EVP_MAX_MD_SIZE];
    unsigned n;
    if (!EVP_Digest("abc", 3, md, &n, EVP_sha256(), NULL)) return 1;
    for (unsigned i = 0; i < n; i++) printf("%02x", md[i]);
    EVP_PKEY *key = EVP_EC_gen("P-256");
    SSL_CTX *c = SSL_CTX_new(TLS_method());
    printf("\n%s %d %d\n", OpenSSL_version(OPENSSL_VERSION), EVP_PKEY_get_bits(key), c != NULL);
    SSL_CTX_free(c);
    EVP_PKEY_free(key);
    return !c || !key;
}

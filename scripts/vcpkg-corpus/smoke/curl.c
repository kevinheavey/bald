#include <curl/curl.h>
#include <stdio.h>
int main(void) {
    curl_global_init(CURL_GLOBAL_ALL);
    puts(curl_version());
    CURL *c = curl_easy_init();
    curl_easy_setopt(c, CURLOPT_URL, "http://127.0.0.1:9/");
    puts(curl_easy_strerror(curl_easy_perform(c)));
    curl_easy_setopt(c, CURLOPT_URL, "file:///C:/Windows/win.ini");
    int code = curl_easy_perform(c);
    curl_easy_cleanup(c);
    curl_global_cleanup();
    return code;
}

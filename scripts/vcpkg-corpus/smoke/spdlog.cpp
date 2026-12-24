#include <spdlog/sinks/stdout_sinks.h>
#include <spdlog/spdlog.h>
int main() {
    auto l = spdlog::stdout_logger_mt("a");
    l->set_pattern("%n %l %v");
    l->info("{} {:.2f}", "text", 2.5);
}

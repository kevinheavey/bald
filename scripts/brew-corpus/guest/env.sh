export PATH=/opt/homebrew/bin:/opt/homebrew/sbin:/usr/bin:/bin:/usr/sbin:/sbin
export http_proxy=http://127.0.0.1:3128 https_proxy=http://127.0.0.1:3128 all_proxy=http://127.0.0.1:3128
export HTTP_PROXY=$http_proxy HTTPS_PROXY=$https_proxy no_proxy=localhost,127.0.0.1,0.0.0.0
export HOMEBREW_NO_AUTO_UPDATE=1 HOMEBREW_NO_ANALYTICS=1 HOMEBREW_NO_ENV_HINTS=1 HOMEBREW_NO_INSTALL_CLEANUP=1
export HOMEBREW_NO_INSTALLED_DEPENDENTS_CHECK=1 HOMEBREW_NO_INSTALL_UPGRADE=1 HOMEBREW_NO_COLOR=1 HOMEBREW_NO_EMOJI=1
[ /opt/corpus/bridge -nt /opt/corpus/bridge.c ] || { pkill -x bridge; clang -O2 -o /opt/corpus/bridge /opt/corpus/bridge.c; }
pgrep -x bridge >/dev/null || { nohup /opt/corpus/bridge >/private/tmp/bridge.log 2>&1 </dev/null & sleep 1; }

set -eu
unset HF_TOKEN
id=$(cat cid)
mkdir -p logs raw
for n; do
 c=$(sed -n "${n}p" build/packages)
 echo "$n $c $(date -u +%T)"
 test ! -e raw/$n
 docker exec "$id" /bin/bash -lc 'timeout 360 bash /seed/capture.sh "$1"' bash "$c" >logs/$n 2>&1 || echo "failed $n"
 docker cp "$id:/corpus/." raw/$n
 tail -1 logs/$n
done

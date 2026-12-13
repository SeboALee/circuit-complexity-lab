#!/bin/bash
# Copy pid 498's proof file (fd 3) whenever it stops growing for 1 s; keep watching (a stall may be a pause).
S=$(dirname "$0"); prev=-1; copied=-1
while kill -0 498 2>/dev/null; do
  cur=$(stat -L -c %s /proc/498/fd/3 2>/dev/null || echo -1)
  if [ "$cur" = "$prev" ] && [ "$cur" != "-1" ] && [ "$cur" != "$copied" ]; then
    cp /proc/498/fd/3 "$S/g8_proof.drup.tmp" && mv "$S/g8_proof.drup.tmp" "$S/g8_proof.drup" && copied=$cur && \
      echo "copied $cur bytes at $(date -u +%H:%M:%S)" >> "$S/watch.log"
  fi
  prev=$cur; sleep 1
done
echo "pid gone at $(date -u +%H:%M:%S); last copy $copied" >> "$S/watch.log"

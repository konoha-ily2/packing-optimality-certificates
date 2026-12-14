#!/bin/sh
# CH1h: reruns 13 cases of the far region (same arguments as in CH1g) with the corrected copies. Output: outer_runs_h1h.jsonl
cd "$(dirname "$0")"
OUT=outer_runs_h1h.jsonl
P="python -X utf8"
$P outer_iv_h1h.py pr8 90 point 0.05 >> $OUT
$P outer_iv_h1h.py ap6 60 point 0.05 >> $OUT
$P outer_iv_h1h.py ap8 45 point 0.05 >> $OUT
$P outer_iv_h1h.py pr6l3 60 tube 0.05 0.05 >> $OUT
$P outer_iv_h1h.py pr8l3 90 tube 0.05 0.05 >> $OUT
$P outer_iv_h1h.py ap5 0 tube 0.05 0.33 >> $OUT
$P outer_iv_h1h.py pr8l15 0 tube 0.05 0.2 >> $OUT
$P outer_iv_h1h.py ap4 0 tube 0.05 0.2 >> $OUT
$P outer_iv_h1h.py pr6l15 0 tube 0.05 0.27 >> $OUT
$P outer_iv_h1h.py pr8l2 0 tube 0.05 0.2 >> $OUT
$P outer_iv_h1h.py pr12l3 0 tube 0.05 0.135 >> $OUT
$P outer_iv_h1h.py pr6l2 60 tube 0.05 0.05 >> $OUT
$P outer_w_h1h.py ap12 30 ltube 0.05 1.0 1 3000000 >> $OUT
echo DONE_H1H

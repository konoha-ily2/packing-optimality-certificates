#!/bin/sh
# NS5f: rerun of the far region (centre_iv_ns5f, outer_iv_ns5f, outer_w_ns5f). Output: outer_runs_ns5f.jsonl
cd "$(dirname "$0")"
OUT=outer_runs_ns5f.jsonl
P="python -X utf8"
$P outer_iv_ns5f.py pr8 90 point 0.05 >> $OUT
$P outer_iv_ns5f.py ap6 60 point 0.05 >> $OUT
$P outer_iv_ns5f.py ap8 45 point 0.05 >> $OUT
$P outer_iv_ns5f.py pr6l2 60 tube 0.05 0.05 >> $OUT
$P outer_iv_ns5f.py pr3 60 tube 0.05 0.05 >> $OUT
$P outer_iv_ns5f.py pr6l3 60 tube 0.05 0.05 >> $OUT
$P outer_iv_ns5f.py pr5l2 0 tube 0.05 0.05 >> $OUT
$P outer_iv_ns5f.py pr5l15 0 tube 0.05 0.05 >> $OUT
$P outer_iv_ns5f.py pr8l3 90 tube 0.05 0.05 >> $OUT
$P outer_iv_ns5f.py pr5 0 tube 0.05 0.33 >> $OUT
$P outer_iv_ns5f.py ap5 0 tube 0.05 0.33 >> $OUT
$P outer_iv_ns5f.py pr6l15 0 tube 0.05 0.27 >> $OUT
$P outer_iv_ns5f.py pr8l15 0 tube 0.05 0.2 >> $OUT
$P outer_iv_ns5f.py pr8l2 0 tube 0.05 0.2 >> $OUT
$P outer_iv_ns5f.py ap4 0 tube 0.05 0.2 >> $OUT
$P outer_iv_ns5f.py pr12l3 0 tube 0.05 0.135 >> $OUT
$P outer_w_ns5f.py pr5l3 0 tube 0.05 1.0 >> $OUT
$P outer_w_ns5f.py ap12 30 ltube 0.05 1.0 1 3000000 >> $OUT
$P exact_upper.py pr6l2 pr3 >> exact_upper_ns5f.jsonl
echo DONE_NS5F

#!/bin/zsh
cd "$(dirname "$0")"
for f in 140_hartnoll_yang_witten_index_is_the_pencil 141_bkl_era_map_and_the_golden_rung 142_hopping_law_is_the_weight_one_automorphy_factor 143_local_euler_factors_at_every_place 144_pencil_is_self_inversive_lee_yang_shape 145_borcherds_indices_are_the_cells 146_four_rings_across_the_tower; do
  echo "== $f $(date +%H:%M:%S)"; sage $f.sage > _out/$f.out.txt 2>&1; echo "   exit $?"
done
echo "== done $(date +%H:%M:%S)"

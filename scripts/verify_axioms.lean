import Erdos580

-- Classic graph theory building blocks
#print axioms Erdos548.tree_free_edge_bound
#print axioms Erdos548.erdos_548
#print axioms Erdos580.Cycles.erdos_gallai_cycles
#print axioms Erdos580.Cycles.proper_cycle_of_cycle_chord
#print axioms Erdos580.Cycles.proper_cycle_of_hamiltonian_edges

-- Diameter <= 5 (Piguet–Stein)
#print axioms Erdos580.erdos_580_diam_le_three
#print axioms Erdos580.erdos_580_diam_le_four
#print axioms Erdos580.Diam5.piguet_stein_diam_le_five
#print axioms Erdos580.Diam5.erdos_580_diam_le_five

-- Paths & path-plus-star (Bazgan–Li–Woźniak)
#print axioms Erdos580.Paths.erdos_580_path_plus_star
#print axioms Erdos580.Paths.erdos_580_all_paths
#print axioms Erdos580.Paths.erdos_580_le_17

-- Infinite families via Erdős–Sós + bipartite peeling
#print axioms Erdos580.Infinite.erdos_580_at_most_five_internal
#print axioms Erdos580.Infinite.erdos_580_diam6_caterpillars
#print axioms Erdos580.Infinite.erdos_580_bipartite_leaf_bound
#print axioms Erdos580.Infinite.erdos_580_many_leaves
#print axioms Erdos580.Infinite.erdos_580_at_most_six_internal
#print axioms Erdos580.Infinite.erdos_580_le_19

-- Spiders via long cycles + unconditional n <= 21
#print axioms Erdos580.Spiders.spider_two_of_proper_cycle
#print axioms Erdos580.Spiders.spider_two_of_hamiltonian_cycle
#print axioms Erdos580.Spiders.spider_three_of_cycle
#print axioms Erdos580.Spiders.erdos_580_spider_two_sublinear
#print axioms Erdos580.Spiders.erdos_580_spider_three_sublinear
#print axioms Erdos580.Spiders.erdos_580_le_21

-- FormalConjectures PR #7133 exact-statement bridges
#print axioms Erdos580.Infinite.komlos_sos_fc_diam_le_five
#print axioms Erdos580.Infinite.erdos_580_fc_at_most_six_internal
#print axioms Erdos580.Infinite.erdos_580_fc_many_leaves
#print axioms Erdos580.Infinite.erdos_580_fc_le_19
#print axioms Erdos580.Spiders.erdos_580_fc_le_21

-- Piguet–Stein (2008) two-star caterpillars, Ramsey tree bound, and C4-free theorem
#print axioms Erdos580.Caterpillars.piguet_stein_two_star_even_of_path
#print axioms Erdos580.Caterpillars.erdos_580_two_star_caterpillar_even
#print axioms Erdos580.Caterpillars.piguet_stein_two_star_odd_of_path
#print axioms Erdos580.Caterpillars.piguet_stein_two_star_caterpillars_of_path
#print axioms Erdos580.Caterpillars.piguet_stein_ramsey_diam_le_five
#print axioms Erdos580.Caterpillars.erdos_580_c4_free
#print axioms Erdos580.Caterpillars.erdos_580_fc_c4_free

-- Kopylov (1977) theorem, sharpened chord lemma, and unconditional n <= 23 (100% kernel)
#print axioms Erdos580.Cycles.non_diagonal_cycle_of_even_edges
#print axioms Erdos580.Kopylov.kopylov_2connected_no_C7
#print axioms Erdos580.Kopylov.dirac_6_hamiltonian
#print axioms Erdos580.Kopylov.eleven_vertex_no_C7_structure
#print axioms Erdos580.Order23.embed_spider_235_of_two_C6
#print axioms Erdos580.Order23.embed_spider_334_of_two_C6
#print axioms Erdos580.Order23.erdos_580_le_23
#print axioms Erdos580.Order23.erdos_580_fc_le_23

-- General Kopylov (1977) theorem for all circumferences c >= 3 (k >= 4) and orders N >= k
#print axioms Erdos580.KopylovGeneral.kopylov_path_cycle_general
#print axioms Erdos580.KopylovGeneral.kopylov_2connected_no_C4
#print axioms Erdos580.KopylovGeneral.kopylov_2connected_general
#print axioms Erdos580.KopylovGeneral.kopylov_2connected_edges
#print axioms Erdos580.KopylovGeneral.kopylov_2connected_no_C8
#print axioms Erdos580.KopylovGeneral.kopylov_2connected_no_C9

-- Small orders through 25, including certificate soundness
#print axioms Erdos580.Order25Class.classify_order8_tree
#print axioms Erdos580.Order25Class.eL_lower_of_order8_tag
#print axioms Erdos580.Order25Cover.check_sound
#print axioms Erdos580.Order25Embed.embed_order8_tag
#print axioms Erdos580.Order25.erdos_580_le_25
#print axioms Erdos580.Order25.erdos_580_fc_le_25

-- Arbitrary host orders
#print axioms Erdos580.Quadratic.spider_thirteen
#print axioms Erdos580.Quadratic.erdos_580_quadratic
#print axioms Erdos580.Quadratic.erdos_580_fc_quadratic
#print axioms Erdos580.Quadratic.erdos_580_fc_tree_le_11
#print axioms Erdos580.Quadratic.erdos_580_fc_tree_le_12
#print axioms Erdos580.Quadratic.color_partition
#print axioms Erdos580.Quadratic.color_part_bound

-- Trees of order thirteen
#print axioms Erdos580.Order13.residual_of_missing
#print axioms Erdos580.Order13.long_arms_of_missing
#print axioms Erdos580.Order13.erdos_580_fc_order13
#print axioms Erdos580.Order13.erdos_580_fc_tree_le_13

-- Trees of order thirteen in hosts of order at least 30
#print axioms Erdos580.Order25Spiders.embed_spider_of_parents_in_L
#print axioms Erdos580.Order30.middle_cycle
#print axioms Erdos580.Order30.balanced
#print axioms Erdos580.Order30.erdos_580_fc_order13_k15
#print axioms Erdos580.Order30.erdos_580_fc_tree_le_13

-- Reducing the remaining cases for host orders 28 and 29
#print axioms Erdos580.Order28.circumference_eight
#print axioms Erdos580.Order28.short_arm_obstruction
#print axioms Erdos580.Order28.erdos_580_fc_even_short
#print axioms Erdos580.Order28.cycle_eight
#print axioms Erdos580.Order28.erdos_580_fc_arm_three
#print axioms Erdos580.Order28.path_nine
#print axioms Erdos580.Order28.erdos_580_fc_path_core
#print axioms Erdos580.Order28.even_leaves
#print axioms Erdos580.Order28Cover.check_sound
#print axioms Erdos580.Order28Cover.pattern_of_covers
#print axioms Erdos580.Order28.fork_pattern
#print axioms Erdos580.Order28.all_patterns
#print axioms Erdos580.Order28.erdos_580_fc_pattern_core
#print axioms Erdos580.Order28.erdos_580_fc_balanced
#print axioms Erdos580.Order28.exit_eight
#print axioms Erdos580.Order28.build255
#print axioms Erdos580.Order28.separation
#print axioms Erdos580.Order28.outer_degree
#print axioms Erdos580.Order28.erdos_580_fc_255
#print axioms Erdos580.Order28.erdos_580_fc_except_four
#print axioms Erdos580.Order28.five_degrees
#print axioms Erdos580.Order28.partition_of_missing
#print axioms Erdos580.Order28.Label.label
#print axioms Erdos580.Order28.Label.exhaustive
#print axioms Erdos580.Order28.Label.sound
#print axioms Erdos580.Order28.classify_core
#print axioms Erdos580.Order28.erdos_580_fc_tree_le_13
#print axioms Erdos580.Order26.no_core
#print axioms Erdos580.Order26.eligible_bound
#print axioms Erdos580.Order26.degree_layers
#print axioms Erdos580.Order26.five_impossible
#print axioms Erdos580.Order26.erdos_580_fc_five_leaves
#print axioms Erdos580.Order26.no_path_nine
#print axioms Erdos580.Order26.path_nine_of_39
#print axioms Erdos580.Order26.erdos_580_fc_path_three
#print axioms Erdos580.Order26.move_vertex
#print axioms Erdos580.Order26.four_strict
#print axioms Erdos580.Order26.four_of_missing
#print axioms Erdos580.Order28.partition_of_coloring
#print axioms Erdos580.Order26Cover.check13_sound
#print axioms Erdos580.Order26Cover.embed
#print axioms Erdos580.Order26.extra_vertex
#print axioms Erdos580.Order26.add_edges
#print axioms Erdos580.Order26.all_patterns_13
#print axioms Erdos580.Order26.low_columns
#print axioms Erdos580.Order26.balanced_impossible
#print axioms Erdos580.Order26.erdos_580_fc_balanced_four
#print axioms Erdos580.Order26.other_patterns_13
#print axioms Erdos580.Order26.erdos_580_fc_four_pattern
#print axioms Erdos580.TreeCatalog.transitions
#print axioms Erdos580.TreeCatalog.grow
#print axioms Erdos580.TreeCatalog.complete9
#print axioms Erdos580.TreeCatalog.rejected_many
#print axioms Erdos580.Order26.at_most_four
#print axioms Erdos580.Order26.forced_color
#print axioms Erdos580.Order26.classify_four
#print axioms Erdos580.Order26.erdos_580_fc_four_leaves
#print axioms Erdos580.Order26.remaining_spiders
#print axioms Erdos580.Order26.no_path_ten
#print axioms Erdos580.Order26.path_ten_of_43
#print axioms Erdos580.Order26.embed_ten
#print axioms Erdos580.Order26.dense_spiders
#print axioms Erdos580.Order26.sparse_of_missing
#print axioms Erdos580.Order26.no_long_cycle_three
#print axioms Erdos580.Order26.no_long_cycle_two

-- Covering cycles and the last seven spiders
#print axioms Erdos580.HighCycle.ore_cover
#print axioms Erdos580.HighCycle.shortest_high_cycle
#print axioms Erdos580.HighCycle.embed_reserved
#print axioms Erdos580.HighCycle.spider_of_chord
#print axioms Erdos580.HighCycle.order13_spider
#print axioms Erdos580.Order27.erdos_580_fc_tree_le_13
#print axioms Erdos580.Order27.erdos_580_fc_le_27
#print axioms Erdos580.Order27.erdos_580_le_27

-- Order fourteen
#print axioms Erdos580.HighCycle.spider_of_rank
#print axioms Erdos580.Order14.residual_of_missing
#print axioms Erdos580.Order14.long_arms_of_missing
#print axioms Erdos580.Order14.three_of_missing
#print axioms Erdos580.Order14.erdos_580_fc_tree_le_14
#print axioms Erdos580.Order14.embed445
#print axioms Erdos580.Order14.erdos_580_fc_three_leaves
#print axioms Erdos580.Order14.remaining
#print axioms Erdos580.Order14.no_core
#print axioms Erdos580.Order14.eligible_bound
#print axioms Erdos580.Order14.column_cap
#print axioms Erdos580.Order14.five_bounds
#print axioms Erdos580.Order14.tight_embed
#print axioms Erdos580.Order14.erdos_580_fc_five_leaves
#print axioms Erdos580.Order14.remaining_four
#print axioms Erdos580.Order14.erdos_580_fc_tree_le_14_ne_four

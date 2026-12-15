(* Hanoi_Main: entry point of the standalone Frame-Stewart CTS development.  It contains no new
   definitions or proofs; it imports everything and lists the main checked results, so that a
   reader can see them in one place.  Results that are proved only on paper are NOT listed here
   (see README.md for the status table). *)
theory Hanoi_Main
  imports Hanoi_Budget Hanoi_Connect Hanoi_Projection Hanoi_TwoLevel
begin

text \<open>Generic CTS results used by the application (Hanoi_CTS_Base, extracted verbatim).\<close>
thm cts.reach_run cts_wf.no_infinite_run cts_wf.hist_length cts_wf.Occ_finite
thm cts_wf.val_eq cts_wf.val_unique cts_wf.val_occ

text \<open>The physical CTS (Hanoi_Physical).\<close>
thm en_h_finite hanoi.valid_step hanoi.reach_valid hanoi.move_back
thm hanoi.legal_perm hanoi.step_perm hanoi.start_perm
thm hanoi.phys_infinite_run hanoi.phys_no_measure

text \<open>The layered CTS and potentials (Hanoi_Layered).\<close>
thm hanoi.mu_lay_dec hanoi.lay_hist_shortest hanoi.lay_count hanoi.potential_lower_bound

text \<open>The budget CTS (Hanoi_Budget).\<close>
thm hanoi_budget.mu_b_dec hanoi_budget.bud_keeps hanoi_budget.budget_exact
thm hanoi_budget.budget_count hanoi_budget.budget_no_early_arrival

text \<open>Tier 1: connectivity (Hanoi_Connect).\<close>
thm conn_general hanoi.connected hanoi.reach_iff_valid

text \<open>Tier 1: exact projected distances, admissible lower bounds, exact pruning with them
  (Hanoi_Projection).\<close>
thm gdist_le gdist_proj_le hblocks_adm disj_blocks_up disj_blocks_down hpdb_adm
thm hanoi_budget.budget_exact_pdb hanoi_budget.budget_count_pdb

text \<open>Tier 1: two stored levels suffice (Hanoi_TwoLevel).\<close>
thm hanoi_budget.adj_level hanoi_budget.two_levels

end

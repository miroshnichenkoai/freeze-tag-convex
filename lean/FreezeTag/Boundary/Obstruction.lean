import FreezeTag.Boundary.Offsets

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary
open FreezeTag.Lin
open FreezeTag.Arc (Form evalF)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} [NeZero n]

def Cycle.Safe (C : Cycle V n) : Prop :=
  ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map C.sites ∧ T.span 0 ≤ 1 + bigLambda V

private theorem sum_forms (n : ℕ) (fs : List Form) (x : ℕ → ℝ) :
    evalF (Model.sumForms n fs) x = (fs.map (fun f => evalF f x)).sum := by
  induction fs with
  | nil => simp [Model.sumForms,Model.eval_constant]
  | cons f fs ih =>
    change evalF (f.add (Model.sumForms n fs)) x = _
    rw [FreezeTag.Arc.evalF_add,ih]; rfl

private theorem singleton_option {x : ℕ → ℝ} {b : Model.Block} {r : Row}
    (mem : [r] ∈ b) (holds : r.Holds x) : Model.BlockHolds x b :=
  ⟨[r],mem,fun q hq => (List.mem_singleton.mp hq) ▸ holds⟩

private theorem fourteen_paired_block (C : Cycle V 14) (hdim : Module.finrank ℝ V = 2)
    (bad : ¬C.Safe) (a : ℕ) : Model.BlockHolds C.readings (Model.pairedFailure a) := by
  classical
  by_contra fail
  let ids := (List.range 7).map (fun i => (a+2*i)%14)
  have no (r : Row) (mem : [r] ∈ Model.pairedFailure a) : ¬r.Holds C.readings :=
    fun h => fail (singleton_option mem h)
  have eq (j k : ℕ) (hk : k≤14) :
      evalF (Model.offset 14 ((a+2*j)%14) k) C.readings = C.arc (a+2*j) k * 16800 := by
    rw [C.eval_offset hdim (Nat.mod_lt _ (by decide)) hk,Cycle.ticks,
      periodic_mod (fun i => C.arc i k) 14 (fun i => C.arc_period hdim i k)]
  have belongs (j : ℕ) : (a+2*j)%14 ∈ ids := by
    apply List.mem_map.mpr
    exact ⟨j%7,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by omega⟩
  apply bad
  apply fourteen_paired C hdim a
  · intro j
    have h := no (Model.lt (Model.constant 14 672) (Model.offset 14 ((a+2*j)%14) 1)) (by
      apply List.mem_append_right; exact List.mem_flatMap.mpr ⟨_,belongs j,by simp⟩)
    rw [Model.lt_holds,Model.eval_constant,eq j 1 (by decide)] at h
    norm_num only [Int.cast_ofNat] at h; linarith
  · intro j
    have h := no (Model.lt (Model.constant 14 2800) (Model.offset 14 ((a+2*j)%14) 2)) (by
      apply List.mem_append_right; exact List.mem_flatMap.mpr ⟨_,belongs j,by simp⟩)
    rw [Model.lt_holds,Model.eval_constant,eq j 2 (by decide)] at h
    norm_num only [Int.cast_ofNat] at h; linarith
  · have h := no (Model.lt (Model.constant 14 2400) (Model.sumForms 14 (ids.map (fun i => Model.offset 14 i 1)))) (by
      exact List.mem_append_left _ (List.mem_singleton.mpr rfl))
    rw [Model.lt_holds,Model.eval_constant,sum_forms] at h
    simp only [ids,List.map_map,Function.comp_def,eq _ 1 (by decide),FreezeTag.Arc.list_sum_map_range,
      ← Finset.sum_mul,Int.cast_ofNat] at h
    linarith

private theorem fourteen_shortcut_block (C : Cycle V 14) (hdim : Module.finrank ℝ V = 2)
    (bad : ¬C.Safe) : Model.BlockHolds C.readings Model.shortcutFailure := by
  classical
  by_contra fail
  have limits (i : ℕ) : C.arc i 1*16800 ≤ 2100 ∧ C.arc i 5*16800 ≤ 7140 ∧
      (C.arc i 4+C.arc i 1)*16800 ≤ 7000 ∧ C.arc i 6*16800 ≤ 8400 := by
    let j := i%14
    have jn : j < 14 := Nat.mod_lt _ (by decide)
    have no (r : Row) (mem : [r] ∈
        [[Model.lt (Model.constant 14 Model.early) (Model.offset 14 j 1)],
         [Model.lt (Model.constant 14 Model.walk) (Model.offset 14 j 5)],
         [Model.lt (Model.constant 14 7000) ((Model.offset 14 j 4).add (Model.offset 14 j 1))],
         [Model.lt (Model.constant 14 Model.half) (Model.offset 14 j 6)]]) :
        ¬ r.Holds C.readings :=
      fun h => fail (singleton_option (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr jn,mem⟩) h)
    have eq (k : ℕ) (hk : k≤14) : evalF (Model.offset 14 j k) C.readings = C.arc i k*16800 := by
      rw [C.eval_offset hdim jn hk,Cycle.ticks]
      exact congrArg (· * 16800) (periodic_mod (fun i => C.arc i k) 14 (fun i => C.arc_period hdim i k) i)
    have l := no _ (List.mem_cons_self ..)
    have m := no _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have r := no _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have e := no _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))
    simp only [Model.lt_holds,Model.eval_constant,FreezeTag.Arc.evalF_add,
      eq 1 (by decide),eq 4 (by decide),eq 5 (by decide),eq 6 (by decide),
      Model.early,Model.walk,Model.half,Int.cast_ofNat,not_lt] at l m r e
    exact ⟨l,m,by linarith,e⟩
  apply bad
  exact fourteen_shortcut C hdim (fun i => by linarith [(limits i).1]) (fun i => by linarith [(limits i).2.1])
    (fun i => by linarith [(limits i).2.2.1]) (fun i => by linarith [(limits i).2.2.2])

theorem failed_model (C : Cycle V n) (hdim : Module.finrank ℝ V = 2) (two : 1 < n)
    (first : ∀ i, C.arc 0 1 ≤ C.arc i 1) (bad : ¬C.Safe) : Model.Bad n C.readings := by
  classical
  have start : Model.BlockHolds C.readings (Model.sorted n) := by
    refine ⟨_,List.mem_singleton.mpr rfl,?_⟩
    intro row hr
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · rw [Model.le_holds,Model.eval_constant,C.eval_offset hdim (List.mem_range.mp hi) (by omega)]
      have ordered := C.clock_mono hdim (Nat.le_succ i)
      dsimp [Cycle.ticks,Cycle.arc]; norm_num; linarith
    · rw [Model.le_holds,C.eval_offset hdim (by omega : 0<n) (by omega),C.eval_offset hdim (List.mem_range.mp hi) (by omega)]
      exact mul_le_mul_of_nonneg_right (first i) (by norm_num)
  intro block mem
  simp only [Model.blocks,List.mem_append,List.mem_singleton,List.mem_flatMap] at mem
  rcases mem with (rfl | ⟨i,hi,rootBlock⟩) | extra
  · exact start
  · obtain ⟨F,sites,times,_,deadline⟩ := C.frame hdim i
    have no : ¬F.Safe := by
      rintro ⟨T, nodes, ht⟩; apply bad
      rw [sites,C.rotated_multiset] at nodes
      exact ⟨T,nodes,by rwa [deadline] at ht⟩
    have idx := List.mem_range.mp hi
    have one : 1 ∈ Model.indices n := Frame.in_indices.mpr ⟨le_rfl,two⟩
    have phase (b : Bool) (k : ℕ) (hk : k ∈ Model.indices n) :=
      C.eval_phase hdim idx F times b hk
    have ef (k : ℕ) (hk : k ∈ Model.indices n) :
        evalF (Model.offset n i k) C.readings = F.phase true k := phase true k hk
    have er (k : ℕ) (hk : k ∈ Model.indices n) :
        evalF (Model.reverseOffset n i k) C.readings = F.phase false k := phase false k hk
    rcases rootBlock with base | central
    · rcases (show block=Model.badSide n i ∨ block=Model.shortage n i by
          simpa only [List.mem_cons,List.not_mem_nil,or_false] using base) with rfl | rfl
      · obtain ⟨b,hb⟩ := F.failing_side no
        obtain ⟨j,hj,k,hk,jk,early,late,half,wide⟩ := F.side_bad b hb
        refine ⟨_,List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_flatMap.mpr
          ⟨j,hj,List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨hk,decide_eq_true jk⟩,rfl⟩⟩⟩,?_⟩
        intro row h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · simpa only [Model.le_holds,Model.eval_constant,Model.walk,Int.cast_ofNat,phase b 1 one] using early
        · simpa only [Model.lt_holds,Model.eval_constant,Model.walk,Int.cast_ofNat,phase b j hj] using late
        · cases b <;> simpa only [Bool.false_eq_true,ite_true,ite_false,Model.le_holds,Model.lt_holds,
            Model.eval_constant,Model.half,Int.cast_ofNat,phase _ k hk] using half
        · simpa only [Model.lt_holds,Model.eval_constant,FreezeTag.Arc.evalF_sub,FreezeTag.Arc.evalF_add,
            Model.early,Model.reserve,Int.reduceSub,Int.cast_ofNat,phase b 1 one,phase b j hj,phase b k hk,
            add_sub_assoc] using wide
      · obtain ⟨a,ha,b,hb,ab,j,hj,fa,fb,qa,qb⟩ := F.shortage no
        have h1 : j+1 ∈ Model.indices n := Frame.in_indices.mpr (by have := (Frame.in_indices.mp ha).1; have := (Frame.in_indices.mp hb).2; omega)
        have h2 : b+1-a-j ∈ Model.indices n := Frame.in_indices.mpr (by have := (Frame.in_indices.mp ha).1; have := (Frame.in_indices.mp hb).2; omega)
        refine ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true ab⟩,
          List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩⟩,?_⟩
        intro row hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · simpa only [Model.lt_holds,Model.eval_constant,Model.walk,Model.early,Model.scale,Int.reduceSub,Int.cast_ofNat,ef a ha,ef b hb,ef (j+1) h1,er _ h2] using fa
        · simpa only [Model.lt_holds,Model.eval_constant,Model.walk,Model.early,Model.scale,Int.reduceSub,Int.cast_ofNat,ef a ha,ef b hb,ef (j+1) h1,er _ h2] using fb
        · simpa only [Model.lt_holds,Model.eval_constant,Model.walk,Model.early,Model.scale,Int.reduceSub,Int.cast_ofNat,ef a ha,ef b hb,ef (j+1) h1,er _ h2] using qa
        · simpa only [Model.lt_holds,Model.eval_constant,Model.walk,Model.early,Model.scale,Int.reduceSub,Int.cast_ofNat,ef a ha,ef b hb,ef (j+1) h1,er _ h2] using qb
    · obtain ⟨j,hj,which⟩ := central
      have actual (b : Bool) : Model.BlockHolds C.readings (Model.central n i j b) := by
        have h := F.central_obstruction no two (Frame.indexOf n true j) b
        change F.phase true j ≤ 7140 ∨ 9660 ≤ F.phase true j ∨
          735 < F.phase b 1 + F.phase true j-8400 ∨ 735 < F.phase b 1+8400-F.phase true j at h
        rcases h with l | r | u | d
        all_goals apply singleton_option (b := Model.central n i j b) (x := C.readings)
        · exact List.mem_cons_self ..
        · simpa only [Model.le_holds,Model.eval_constant,Model.walk,Int.cast_ofNat,ef _ hj] using l
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · simpa only [Model.le_holds,Model.eval_constant,Model.scale,Model.walk,Int.reduceSub,Int.cast_ofNat,ef _ hj] using r
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · simpa only [Model.lt_holds,Model.eval_constant,Model.scale,Model.walk,Model.early,Model.half,Model.reserve,
            Int.reduceSub,Int.cast_ofNat,FreezeTag.Arc.evalF_add,FreezeTag.Arc.evalF_sub,ef _ hj,phase b 1 one] using u
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
        · simpa only [Model.lt_holds,Model.eval_constant,Model.scale,Model.walk,Model.early,Model.half,Model.reserve,
            Int.reduceSub,Int.cast_ofNat,FreezeTag.Arc.evalF_add,FreezeTag.Arc.evalF_sub,ef _ hj,phase b 1 one] using d
      rcases (show block = Model.central n i j true ∨ block = Model.central n i j false by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using which) with rfl | rfl
      · exact actual true
      · exact actual false
  · split at extra
    · rename_i h; subst n
      simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
      rcases extra with rfl | rfl | rfl
      · exact fourteen_paired_block C hdim bad 0
      · exact fourteen_paired_block C hdim bad 1
      · exact fourteen_shortcut_block C hdim bad
    · contradiction

theorem sphere_of_refutation (hdim : Module.finrank ℝ V = 2) (two : 1 < n)
    (test : ∀ x : ℕ → ℝ, ¬Model.Bad n x) (p : Fin n → V) (hp : ∀ i, ‖p i‖ = 1) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p ∧ T.span 0 ≤ 1+bigLambda V := by
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim,Complex.finrank_real_complex])
  obtain ⟨σ,C,sites⟩ := cycle_of_sites e p hp
  obtain ⟨D,same,minimum⟩ := C.shortest_rotation hdim
  have safe : D.Safe := by
    by_contra fail
    exact test _ (failed_model D hdim two minimum fail)
  obtain ⟨T,nodes,ht⟩ := safe
  rw [same,sites,← Multiset.map_map,Multiset.map_univ_val_equiv] at nodes
  exact ⟨T,nodes,ht⟩

end FreezeTag.Disk.Boundary

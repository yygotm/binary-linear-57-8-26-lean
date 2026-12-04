import Binary57.DoubleEnergy
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open scoped BigOperators Classical
set_option maxRecDepth 6144
set_option maxHeartbeats 500000
variable {C : BinaryCode 57} {D : Chart C 4 4} {A : FiveFrame D} {v : Fin 5 → V} {d : V}
variable (G : A.Family v d)

theorem outside_signed (T : V → ℤ) (u d : V) :
    ∑ ξ∈outerSet d,walsh T ξ*sign (dot ξ u)=8*(T u-T (u+d)) := by
  have a := walsh_inversion T u
  have b := walsh_inversion T (u+d)
  change (∑ ξ,walsh T ξ*sign (dot u ξ))=16*T u at a
  change (∑ ξ,walsh T ξ*sign (dot (u+d) ξ))=16*T (u+d) at b
  have row (ξ : V) :
      walsh T ξ*sign (dot u ξ)-walsh T ξ*sign (dot (u+d) ξ)=
        2*(if dot d ξ≠0 then walsh T ξ*sign (dot ξ u) else 0) := by
    rw [dot_add_left,sign_add,dot_comm ξ u]
    by_cases e : dot d ξ=0
    · rw [if_neg (not_not.mpr e),e,show sign 0=1 by decide]; ring
    · rw [if_pos e,show sign (dot d ξ)= -1 by simp [sign,e]]; ring
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun ξ _ => row ξ)
  rw [Finset.sum_sub_distrib,a,b,←Finset.mul_sum,←Finset.sum_filter] at eq
  change _=2*∑ ξ∈outerSet d,walsh T ξ*sign (dot ξ u) at eq; omega

theorem Family.row_two (ne : d≠0) (w : G.R.width=2) :
    (∑ ξ∈outerSet d,walsh G.R.T ξ*sign (dot ξ (∑ i,v i)))=0 ∧ G.R.Freq=2 := by
  obtain ⟨bits,disj,fq⟩ := G.R.root_two ne w G.strong
  obtain ⟨l,c⟩ : G.R.l=0 ∧ G.R.c=0 := by rcases G.R.width_cases ne with h|h|h|h <;> simp_all
  let ρ := ∑ i,v i
  have atρ : G.R.T ρ=1 := by rw [G.root]; exact A.root_height v
  have pp (x : V) : smallBit d G.R.l G.R.c x=if x=0 ∨ x=d then 1 else 0 := by
    rw [l,c]; by_cases a : x=0 <;> by_cases b : x=d <;> simp_all [smallBit,bitValue,spike,atom,dot] <;> decide
  have endpoints (x : V) (e : x=0 ∨ x=d) : G.R.T x=1 := by
    have p := G.R.parts x; rw [pp,if_pos e] at p
    have k := bits x
    by_cases z : G.R.k x=0
    · omega
    · have h := disj x (k.resolve_left z); rw [pp,if_pos e] at h; contradiction
  have left : ρ=0 ∨ ρ=d := by
    by_contra e; have h := G.R.parts ρ; rw [atρ,pp,if_neg e] at h; omega
  have right : ρ+d=0 ∨ ρ+d=d := by rcases left with h|h <;> simp [h,add_eq_zero_iff_eq]
  refine ⟨?_,fq⟩
  change (∑ ξ∈outerSet d,walsh G.R.T ξ*sign (dot ξ ρ))=0
  rw [outside_signed,atρ,endpoints _ right]; norm_num

theorem Family.sum_zero (f : G.R.Freq=0) : (∑ ξ∈outerSet d,walsh G.R.T ξ*sign (dot ξ (∑ i,v i)))=0 := by
  have empty := Finset.card_eq_zero.mp f
  apply Finset.sum_eq_zero; intro ξ h
  have eq : walsh G.R.T ξ=0 := by
    by_contra nz
    have a : ξ∈G.R.active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2,nz⟩
    rw [empty] at a; exact Finset.notMem_empty _ a
  rw [eq,zero_mul]

theorem Family.sum_eight (ne : d≠0) (j : dot d G.R.l≠0) :
    (∑ ξ∈outerSet d,walsh G.R.T ξ*sign (dot ξ (∑ i,v i)))=
      walsh G.R.T G.R.l*sign (dot G.R.l (∑ i,v i)) := by
  apply Finset.sum_eq_single_of_mem G.R.l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j⟩)
  intro ξ h n
  have z : walsh G.R.T ξ=0 := by
    by_contra nz
    have a : ξ∈G.R.active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2,nz⟩
    rw [(G.R.unique_linear ne j).1,Finset.mem_singleton] at a; exact n a
  rw [z,zero_mul]

theorem Family.only_frequency (ne : d≠0) (z : edges D) (ln : (G.N z).l≠0)
    (no : (G.N z).l∉(G.N z).active) : (G.N z).Freq=0 := by
  by_cases j : dot d (G.N z).l=0
  · exact (G.N z).nolinear ne ln j
  · have h := ((G.N z).unique_linear ne j).1
    exact (no (h ▸ Finset.mem_singleton_self _)).elim

end Binary57.FiveFrame

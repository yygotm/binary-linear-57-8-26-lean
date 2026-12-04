import Binary57.OddCanonicalFrames

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def bits8 (n:ℕ):Word 8:=fun i=>if n.testBit i.val then 1 else 0
def commonA : Word 8:=bits8 27
def commonB : Word 8:=bits8 96
def shortPair : Word 8:=bits8 3
def longPair1 : Word 8:=bits8 24
def longPair2 : Word 8:=bits8 96
def threePairs : Finset (Word 8):={shortPair,longPair1,longPair2}
def elevenRoot : Word 8:=bits8 246
def elevenFrame : Finset (Word 8):={shortPair,longPair1,longPair2,elevenRoot,bits8 141}

theorem common_counts :
    shortCounts commonA commonB 0=1 ∧ longCounts commonA commonB 0=1 ∧
    pairs (shortCounts commonA commonB) (longCounts commonA commonB)=[(2,2),(0,2),(0,0)]:=by decide

theorem common_three_pairs : ∀ x:Word 8,oddSpace commonA commonB x → wt x=2 → x∈threePairs:=by decide +kernel
theorem common_pairs_valid : ∀ x∈threePairs,oddSpace commonA commonB x ∧ wt x=2:=by decide +kernel

theorem complete_frame (Γ U:Finset (Word 8)) (f:ModelInput.FrameProperties Γ)
    (incl:U⊆Γ) (size:U.card=4):
    Γ=insert (∑ x∈U,x) U:=by
  let T:=Γ \ U
  have c:T.card=1:=by
    change (Γ \ U).card=1
    rw [Finset.card_sdiff_of_subset incl,f.size,size]
  obtain ⟨y,hy⟩:=Finset.card_eq_one.mp c
  have t:=Finset.sum_sdiff (f:=id) incl
  change (∑ x∈T,x)+(∑ x∈U,x)=∑ x∈Γ,x at t
  rw [hy,Finset.sum_singleton,f.sum] at t
  have e:y=∑ x∈U,x:=(add_eq_zero_iff_eq _ _).mp t
  ext w
  rw [←e,Finset.mem_insert]
  exact ⟨fun wΓ=>by
    by_cases m:w∈U
    · exact Or.inr m
    · have x:w∈T:=Finset.mem_sdiff.mpr ⟨wΓ,m⟩
      rw [hy,Finset.mem_singleton] at x
      exact Or.inl x,
    fun x=>x.elim (fun z=>z ▸ (Finset.mem_sdiff.mp (show y∈T from hy.symm ▸ Finset.mem_singleton_self y)).1) (fun h=>incl h)⟩

private theorem eleven_pairs_plus_root (Γ:Finset (Word 8)) (F:ModelInput.FrameProperties Γ)
    (inc:threePairs⊆Γ) (s:Word 8) (sm:s∈Γ) (sv:oddSpace commonA commonB s) (sw:wt s=6):
    ∃ p:Equiv.Perm (Fin 8),
      Binary57.Cost.permute p firstThree=firstThree ∧
      (∀ x,twoChecks commonA commonB x↔twoChecks commonA commonB (Binary57.Cost.permute p x)) ∧
      Binary57.Cost.permute p s=elevenRoot ∧ Γ.image (Binary57.Cost.permute p)=elevenFrame:=by
  let U:=insert s threePairs
  have s0:s∉threePairs:=fun e=>by have h:wt s=2:=(common_pairs_valid s e).2; omega
  have usize:U.card=4:=by
    change (insert s threePairs).card=4
    rw [Finset.card_insert_of_notMem s0,show threePairs.card=3 by decide]
  have uU:U⊆Γ:=by intro x m; rcases Finset.mem_insert.mp m with rfl|m; exact sm; exact inc m
  have f:=complete_frame Γ U F uU usize
  have n:s≠bits8 123:=by
    intro h
    have eq:(∑ x∈U,x)=0:=by subst s; decide
    exact F.nonzero (by rw [f,eq]; exact Finset.mem_insert_self _ _)
  let P (l r:Bool):Equiv.Perm (Fin 8):=
    (if l then Equiv.swap 0 1 else Equiv.refl _).trans (if r then Equiv.swap 3 4 else Equiv.refl _)
  have classify:
      ∀ s:Word 8,oddSpace commonA commonB s→wt s=6→s≠bits8 123→
      ∃ l r:Bool,Binary57.Cost.permute (P l r) s=elevenRoot:=by decide +kernel
  obtain ⟨l,r,z⟩:=classify s sv sw n
  have fixed:
      ∀ l r:Bool,Binary57.Cost.permute (P l r) firstThree=firstThree ∧
        (∀ x,twoChecks commonA commonB x↔twoChecks commonA commonB (Binary57.Cost.permute (P l r) x)) ∧
        threePairs.image (Binary57.Cost.permute (P l r))=threePairs:=by decide +kernel
  have ⟨a,b,c⟩:=fixed l r
  let V:=Binary57.Cost.permute (P l r)
  have e:U.image V=insert elevenRoot threePairs:=by
    change (insert s threePairs).image V=_
    rw [Finset.image_insert,z,c]
  have sum:V (∑ x∈U,x)=bits8 141:=by
    rw [map_sum]
    have h:(∑ x ∈ U.image V,x)=∑ x∈U,V x:=Finset.sum_image (f:=id) V.injective.injOn
    rw [←h,e]
    decide
  refine ⟨P l r,a,b,z,?_⟩
  rw [f,Finset.image_insert,sum,e]
  decide

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 8} {L:Submodule F (Word 6)}

theorem canonical_eleven_frame (K:CanonicalInput T L commonA commonB) (Q:L→F)
    (f:ModelInput.FrameProperties (K.gamma Q)) (s:L) (sv:s≠0)
    (s6:wt (K.value s)=6) (s0:Q s=0)
    (all:∀ x:L,wt (K.value x)=2→Q x=0):
    ∃ J:CanonicalInput T L commonA commonB,J.value s=elevenRoot∧J.gamma Q=elevenFrame:=by
  have inc:threePairs⊆K.gamma Q:=by
    intro x m
    obtain ⟨v,h⟩:=(K.value_mem x).mpr (common_pairs_valid x m).1
    subst x
    have w:wt (K.value v)=2:=(common_pairs_valid _ m).2
    have n:v≠0:=fun h=>by rw [h,map_zero,show wt (0:Word 8)=0 by decide] at w; omega
    exact (K.gamma_iff Q v).mpr ⟨n,all v w⟩
  obtain ⟨p,fix,tr,s',f'⟩:=eleven_pairs_plus_root (K.gamma Q) f inc (K.value s)
    ((K.gamma_iff Q s).mpr ⟨sv,s0⟩) ((K.value_mem _).mp ⟨s,rfl⟩) s6
  obtain ⟨J,h⟩:=K.relabel p fix tr
  exact ⟨J,(h s).trans s',(K.gamma_relabel Q J p h).trans f'⟩

end Binary57.EightOdd

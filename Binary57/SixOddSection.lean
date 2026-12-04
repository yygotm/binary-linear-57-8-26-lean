import Binary57.SixAuxOddCheck
import Binary57.SixAuxNonsingThirteen
import Binary57.SixAuxNonsingSelection
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

variable {C:BinaryCode 57} (D:Chart C 6 2)

def oddCheckWord (three:Bool):Word 6:=if three then ![1,1,1,0,0,0] else unit 6 0
def oddCuts (three:Bool):Submodule F (Word 6):=
  ((Binary60.dotLin (oddCheckWord three)).prod (Binary60.dotLin 1)).ker

instance (b:Bool) (x:Word 6):Decidable (x∈oddCuts b):=
  decidable_of_iff (dot x (oddCheckWord b)=0 ∧ dot x 1=0)
    (by
      rw [oddCuts,LinearMap.mem_ker]
      change _ ↔ (dot x (oddCheckWord b),dot x 1)=(0,0)
      exact iff_of_eq (Prod.mk.injEq _ _ _ _).symm)

theorem odd_cuts_dim (three:Bool):Module.finrank F (oddCuts three)=4:=by
  let B:Word 6→ₗ[F] F×F:=(Binary60.dotLin (oddCheckWord three)).prod (Binary60.dotLin 1)
  have sur:Function.Surjective B:=by
    intro p
    exact (by decide +kernel : ∀ b:Bool,∀ p:F×F,∃ x:Word 6,
      ((Binary60.dotLin (oddCheckWord b)).prod (Binary60.dotLin 1)) x=p) three p
  have dim:=B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,Module.finrank_self,Module.finrank_fin_fun] at dim
  change 1+1+Module.finrank F (oddCuts three)=6 at dim
  omega

def oddRoot (kernelSum:Bool) (p:Word 2):F:=
  if kernelSum then p 0+p 0*p 1 else hyper p

structure OddSixCoordinates (T:ExcessEvaluation D 6) (kernelSum:Bool) where
  E:(Word 2×Word 4)≃ₗ[F] Word 6
  three:Bool
  perm:Equiv.Perm (Fin 6)
  J:Word 4≃ₗ[F] oddCuts three
  valLaw:∀ p w,Binary57.Cost.permute perm (T.eval (E (p,w)))=(J w).val+p 1 • (1:Word 6)
  form:∀ p w,D.qBase (E (p,w))=oddRoot kernelSum p+ell4 w

private theorem axis_add (f:(Word 2×Word 4)→ₗ[F] Word 6)
    (zero:f (unit 2 0,0)=0) (one:f (unit 2 1,0)=1) (p:Word 2) (w:Word 4):
    f (p,w)=f (0,w)+p 1 • (1:Word 6) :=by
  have h:(p,w)=(0,w)+(p 0 • (unit 2 0,(0:Word 4)))+(p 1 • (unit 2 1,(0:Word 4))):=by
    apply Prod.ext
    · simpa only [Prod.fst_add,Prod.smul_fst,zero_add] using SixOddRankFive.word_two_coords p
    · simp
  calc
    _=f ((0,w)+(p 0 • (unit 2 0,(0:Word 4)))+(p 1 • (unit 2 1,(0:Word 4)))):=congrArg f h
    _=_:=by rw [map_add,map_add,map_smul,map_smul,zero,one,smul_zero,add_zero]

theorem odd_chart_of_plane (T:ExcessEvaluation D 6) (b:Bool)
    (E:(Word 2×Word 4)≃ₗ[F] Word 6)
    (ker:∀ x,x∈T.eval.ker↔x=0∨x=E (unit 2 0,0))
    (full:T.eval (E (unit 2 1,0))=1)
    (form:∀ p w,D.qBase (E (p,w))=oddRoot b p+ell4 w)
    (ev:∀ x:C,2∣wt x.val) (par:∀ x,2∣wt (T.eval x)):
    Nonempty (OddSixCoordinates D T b) :=by
  let z:=E (unit 2 0,0)
  obtain ⟨a,ha⟩:=D.evaluation_check T ev z ker
  have r:D.quotientPair z (E (unit 2 1,0))=1:=by
    have e:=D.base_add_symm ev z (E (unit 2 1,0))
    change D.qBase (E (unit 2 0,0)+E (unit 2 1,0))=_ at e
    rw [←map_add,show (unit 2 0,(0:Word 4))+(unit 2 1,0)=(unit 2 0+unit 2 1,0) by simp,
      show z=E (unit 2 0,0) from rfl,form,form,form] at e
    exact (by decide : ∀ b:Bool,∀ x:F,
      oddRoot b (unit 2 0+unit 2 1)+ell4 0=
      oddRoot b (unit 2 0)+ell4 0+(oddRoot b (unit 2 1)+ell4 0)+x→x=1) b _ e
  have odd:dot (1:Word 6) a=1:=by rw [←full,←ha,r]
  obtain ⟨a',wa,eq⟩:=D.short_odd_check T a par odd
  let bit:=decide (wt a'=3)
  have eqwt:wt a'=wt (oddCheckWord bit):=by
    change wt a'=wt (oddCheckWord (decide (wt a'=3)))
    rcases wa with w|w
    · rw [w]; decide
    · rw [w]; decide
  obtain ⟨e,ea⟩:=equal_weight_permutation a' (oddCheckWord bit) eqwt
  let P:=Binary57.Cost.permute e
  let L:Word 4→ₗ[F] Word 6:=P.toLinearMap.comp (T.eval.comp
    (E.toLinearMap.comp (LinearMap.inr F (Word 2) (Word 4))))
  have lp (w:Word 4):dot (L w) (oddCheckWord bit)=0:=by
    change dot (P (T.eval (E (0,w)))) (oddCheckWord bit)=0
    rw [←ea,coordinate_permute_dot,eq,←ha]
    have q:=D.base_add_symm ev z (E (0,w))
    change D.qBase (E (unit 2 0,0)+E (0,w))=_ at q
    rw [←map_add,show (unit 2 0,(0:Word 4))+((0:Word 2),w)=(unit 2 0,w) by simp,
      show z=E (unit 2 0,0) from rfl,form,form,form] at q
    have t : ∀ b:Bool,oddRoot b 0=0:=by decide
    rw [t,zero_add,show ell4 0=0 by decide,add_zero] at q
    exact (by decide : ∀ a b:F,a=a+b→b=0) _ _ q
  have lm (w:Word 4):L w∈oddCuts bit :=by
    rw [oddCuts,LinearMap.mem_ker]
    change (dot (L w) (oddCheckWord bit),dot (L w) 1)=(0,0)
    apply Prod.ext (lp w)
    apply (mem_evenSix _).mpr
    change 2∣wt (P (T.eval (E (0,w))))
    rw [coordinate_permute_wt e]
    exact par _
  let K:=L.codRestrict _ lm
  have ki:Function.Injective K:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w eq
    have naked:(K w).val=(0:(oddCuts bit)).val:=congrArg Subtype.val eq
    change L w=0 at naked
    have no:P (T.eval (E (0,w)))=0:=naked
    have k:E (0,w)∈T.eval.ker:=LinearMap.mem_ker.mpr (P.map_eq_zero_iff.mp no)
    rcases (ker _).mp k with h|h
    · exact congrArg Prod.snd (E.map_eq_zero_iff.mp h)
    · exact congrArg Prod.snd (E.injective h)
  have rr:K.range=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj ki,Module.finrank_fin_fun,odd_cuts_dim]
  let J:=LinearEquiv.ofBijective K ⟨ki,LinearMap.range_eq_top.mp rr⟩
  have p1:P (1:Word 6)=1:=rfl
  have z0:T.eval (E (unit 2 0,0))=0:=LinearMap.mem_ker.mp ((ker _).mpr (Or.inr rfl))
  let f:=P.toLinearMap.comp (T.eval.comp E.toLinearMap)
  refine ⟨⟨E,bit,e,J,fun p w=>?_,form⟩⟩
  exact axis_add f (by change P (T.eval (E (unit 2 0,0)))=0; rw [z0,map_zero])
    (by change P (T.eval (E (unit 2 1,0)))=1; rw [full,p1]) p w

theorem rank_five_nonsing_chart (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (h:ℕ) (hh:h=5∨h=6∨h=7) (s:D.qBase D.markSum=1) (ns:D.markSum≠0)
    (T:ExcessEvaluation D 6) (Q:Word 6→F)
    (par:∀ x,2∣wt (T.eval x)) (dim:Module.finrank F T.eval.range=5)
    (law:∀ x≠0,(wt (T.eval x):ℤ)=2*((D.qBase x).val:ℤ)+2*(Q x).val+4*D.signedMarks h x):
    Nonempty (OddSixCoordinates D T (decide (h=6))) :=by
  by_cases a:h=6
  · subst h
    obtain ⟨y,ey,_,_,ker,E,ez,ey',form⟩:=D.six_nonsing_thirteen_plane hk ev hi br hr empty ns s T Q par dim law
    exact D.odd_chart_of_plane T true E (fun x=>by rw [ez]; exact ker x)
      (by rw [ey',ey]) form ev par
  · have ep:eps h=1:=by
      rcases hh with hh|hh|hh
      · rw [hh]; decide
      · exact (a hh).elim
      · rw [hh]; decide
    obtain ⟨H⟩:=D.odd_six_rank_five hk ev hf hi br hr empty T Q h s ns ep dim law
    have q0:T.eval (H.coordinates (unit 2 1,0))=1:=by
      rw [H.eval_coordinates,show H.evalSection 0=0 from H.evalSection.map_zero,zero_add]
      exact (by decide : (unit 2 1 1:F) • (1:Word 6)=1)
    have bit:decide (h=6)=false:=by simp [a]
    rw [bit]
    exact D.odd_chart_of_plane T false H.coordinates (fun x=>by rw [H.point_z]; exact H.ker x)
      q0 H.form ev par

end Binary57.Chart

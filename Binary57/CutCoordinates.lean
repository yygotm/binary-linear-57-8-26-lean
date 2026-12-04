import Binary57.CutDirectionValue
import Binary57.PairNormalOrbit0
import Binary57.PairNormalOrbit1
import Binary57.PairNormalOrbit2
import Binary57.Aux36Coordinates
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Symplectic PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def cutU (h:ℕ) : Word 6:=if h=7 then pt 16 else pt 1
def cutS (h:ℕ) : Word 6:=if h=5 then pt 14 else if h=6 then pt 7 else pt 32

theorem cut_coordinates (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (h:ℕ) (lo:5≤h) (hi:h≤7)
    (u:Word 6) (nu:u≠0) (ns:D.markSum≠0)
    (qu:D.qBase u=(if h=7 then 0 else 1)) (qs:D.qBase D.markSum=0)
    (prod:D.quotientPair u D.markSum=(if h=6 then 0 else 1)) :
    ∃ e:Word 6≃ₗ[F] Word 6,e (cutU h)=u ∧ e (cutS h)=D.markSum ∧ ∀ x,D.qBase (e x)=q4Model x := by
  obtain ⟨j,law⟩:=D.model_coordinates hk ev hr true br
  let A:PlaneMap D true:=⟨j,law⟩
  let a:=j.symm u
  let b:=j.symm D.markSum
  have ua:j a=u:=j.apply_symm_apply u
  have sb:j b=D.markSum:=j.apply_symm_apply D.markSum
  have az:a≠0:=fun z=>nu (by rw [←ua,z,map_zero])
  have bz:b≠0:=fun z=>ns (by rw [←sb,z,map_zero])
  have va:Q a=(if h=7 then 0 else 1):=(law a).symm.trans (by rw [ua]; exact qu)
  have vb:Q b=0:=(law b).symm.trans (by rw [sb]; exact qs)
  have p:P a b=(if h=6 then 0 else 1):=(A.polar ev a b).symm.trans (by rw [ua,sb]; exact (dot_comm _ _).trans prod)
  have ab:a≠b:=by
    intro z
    by_cases seven:h=7
    · have t:P a b=1:=by rw [p]; simp [seven]
      rw [z,(by decide +kernel : ∀ t:V,P t t=0) b] at t
      exact zero_ne_one t
    · rw [if_neg seven,z,vb] at va
      exact zero_ne_one va
  have pack (c d:V) (E:V≃ₗ[F] V) (ec:E (cutU h)=c) (ed:E (cutS h)=d)
      (iso:∀ x,Q (E x)=q4Model x) (f:V≃ₗ[F] V) (fa:f a=c) (fb:f b=d) (no:∀ x,Q (f x)=Q x):
      ∃ e:Word 6≃ₗ[F] Word 6,e (cutU h)=u ∧ e (cutS h)=D.markSum ∧ ∀ x,D.qBase (e x)=q4Model x := by
    refine ⟨E.trans (f.symm.trans j),?_,?_,?_⟩
    · change j (f.symm (E (cutU h)))=u; rw [ec,←fa,f.symm_apply_apply,ua]
    · change j (f.symm (E (cutS h)))=D.markSum; rw [ed,←fb,f.symm_apply_apply,sb]
    · intro x; change D.qBase (j (f.symm (E x)))=_
      rw [law]
      change Q (f.symm (E x))=_
      rw [←no (f.symm (E x)),f.apply_symm_apply,iso]
  rcases (show h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl
  · obtain ⟨f,fa,fb,no⟩:=pair0 a b az bz ab va vb p
    exact pack _ _ modelMap q4_model_pins.1 q4_model_pins.2.1 q4_map f fa fb no
  · obtain ⟨f,fa,fb,no⟩:=pair1 a b az bz ab va vb p
    exact pack _ _ modelMap q4_model_pins.1 q4_model_pins.2.2 q4_map f fa fb no
  · obtain ⟨f,fa,fb,no⟩:=pair2 a b az bz ab va vb p
    exact pack _ _ modelFifteen q15_model_pins.1 q15_model_pins.2 q15_map f fa fb no
end Binary57.Chart

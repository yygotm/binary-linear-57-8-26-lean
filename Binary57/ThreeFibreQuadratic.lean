import Binary57.NineOneCubic
namespace Binary57.ThreeFibre
open Binary58 BinaryBasics CodeArithmetic Isotropic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

 
def value (c l a b p q s:F) (u:Word 3):F:=
  c+l*u 0+a*u 1+b*u 2+p*u 0*u 1+q*u 0*u 2+s*u 1*u 2

def kernel (p q s:F):Word 3:=![s,q,p]

theorem value_period : ∀ c l a b p q s:F,∀ u:Word 3,
    value c l a b p q s (u+kernel p q s) = value c l a b p q s u+
      (value c l a b p q s (kernel p q s)+c) :=by decide +kernel

theorem half_parity : ∀ c l a b p q s t:F,
    (∑ r:Word 2,value c l a b p q s ![t,r 0,r 1])=s:=by decide +kernel

theorem low_rank : ∀ c l a b:F, let w:=mass (value c l a b 0 0 0)
    if l=0 ∧ a=0 ∧ b=0 then w=0 ∨ w=8 else w=4 :=by decide +kernel

theorem high_rank : ∀ c l a b p q s:F, (p≠0 ∨ q≠0 ∨ s≠0) →
    let w:=mass (value c l a b p q s)
    if value c l a b p q s (kernel p q s)+c=1 then w=4 else w=2 ∨ w=6 :=by decide +kernel

theorem value_kernel : ∀ c l a b p q s:F,
    value c l a b p q s (kernel p q s)+c=l*s+a*q+b*p+p*q*s:=by decide +kernel

theorem kernel_nonzero : ∀ p q s:F,(p≠0 ∨ q≠0 ∨ s≠0)→kernel p q s≠0:=by decide

theorem quadratic_coefficients (g:Word 3→F) (dg:degreeLE 2 g) (u:Word 3):
    let c:=g 0
    let A:=polarMap dg
    let e:=unit 3
    g u=value c (g (e 0)+c) (g (e 1)+c) (g (e 2)+c)
      (dot (e 0) (A (e 1))) (dot (e 0) (A (e 2))) (dot (e 1) (A (e 2))) u := by
  dsimp only
  let c:=g 0
  let A:=polarMap dg
  let e:=unit 3
  let x:=u 0 • e 0
  let y:=u 1 • e 1
  let z:=u 2 • e 2
  have sum:x+y+z=u:=(by decide +kernel : ∀ u:Word 3,u 0 • unit 3 0+u 1 • unit 3 1+u 2 • unit 3 2=u) u
  have a:=hasPolar_of_degree dg
  conv_lhs => rw [←sum,a (x+y) z,a x y,dot_add_left]
  have gs (k:F) (v:Word 3):g (k • v)=c+k*(g v+c):=by
    rcases Binary60.Low.bitCases k with rfl|rfl
    · simp [c]
    · rw [one_smul,one_mul]
      have h:=CharTwo.add_self_eq_zero c
      linear_combination -h
  have dots (b d:F) (s t:Word 3): dot (b • s) (A (d • t))=b*d*dot s (A t):=by
    rw [map_smul]
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  dsimp only [x,y,z]
  rw [gs,gs,gs,dots,dots,dots]
  unfold value c e A
  have t:=CharTwo.add_self_eq_zero (g 0)
  linear_combination 2*t

end Binary57.ThreeFibre

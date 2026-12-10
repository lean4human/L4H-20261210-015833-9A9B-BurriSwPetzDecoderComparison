import Mathlib

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder Kronecker
open Matrix

abbrev Burri.A := Fin 2
abbrev Burri.E (B : Type) := Burri.A × B
abbrev Burri.P (B : Type) := Burri.A × Burri.E B

structure Burri.Data (B : Type) where
  rho : Matrix Burri.A Burri.A ℂ
  isometry : Matrix (B × Burri.E B) Burri.A ℂ
  prepare : Matrix (Burri.P B) B ℂ
  W : Matrix (Burri.P B) (Burri.P B) ℂ

structure Burri.Channel (A B : Type) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] where
  cp : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ)
  trace_preserving : ∀ T : CStarMatrix A A ℂ, Matrix.trace (cp T) = Matrix.trace T

noncomputable def Burri.Channel.action {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (channel : Burri.Channel A B) (T : Matrix A A ℂ) :
    Matrix B B ℂ :=
  CStarMatrix.ofMatrix.symm (channel.cp (CStarMatrix.ofMatrix T))

noncomputable def Burri.vector (rho : Matrix Burri.A Burri.A ℂ) (p : Burri.A × Burri.A) : ℂ :=
  cfc Real.sqrt rho p.2 p.1

noncomputable def Burri.pure (rho : Matrix Burri.A Burri.A ℂ) :
    Matrix (Burri.A × Burri.A) (Burri.A × Burri.A) ℂ :=
  Matrix.vecMulVec (Burri.vector rho) (star (Burri.vector rho))

noncomputable def Burri.fidelity (rho : Matrix Burri.A Burri.A ℂ)
    (action : Matrix Burri.A Burri.A ℂ → Matrix Burri.A Burri.A ℂ) : ℝ :=
  let v := Burri.vector rho
  let T := Burri.pure rho
  let recovered : Matrix (Burri.A × Burri.A) (Burri.A × Burri.A) ℂ :=
    fun p q => action (fun i j => T (p.1, i) (q.1, j)) p.2 q.2
  (star v ⬝ᵥ (recovered *ᵥ v)).re

def Burri.Data.noiseKraus {B : Type} (d : Burri.Data B) (e : Burri.E B) :
    Matrix B Burri.A ℂ :=
  fun b i => d.isometry (b, e) i

noncomputable def Burri.Data.amplitude {B : Type} (d : Burri.Data B) : Matrix (Burri.P B) B ℂ :=
  fun p b => ∑ i : Burri.A, Burri.vector d.rho (p.1, i) * d.isometry (b, p.2) i

noncomputable def Burri.Data.complement {B : Type} [Fintype B] (d : Burri.Data B) :
    Matrix (Burri.P B) (Burri.P B) ℂ :=
  fun p q => ∑ b : B, d.amplitude p b * star (d.amplitude q b)

noncomputable def Burri.Data.environment {B : Type} [Fintype B] (d : Burri.Data B) :
    Matrix (Burri.E B) (Burri.E B) ℂ :=
  fun e f => ∑ r : Burri.A, d.complement (r, e) (r, f)

noncomputable def Burri.Data.sourceMatrix {B : Type} [Fintype B] [DecidableEq B]
    (d : Burri.Data B) : Matrix (Burri.P B) (Burri.P B) ℂ :=
  (CFC.sqrt (Matrix.kronecker d.rho d.environment) * CFC.sqrt d.complement).transpose

noncomputable def Burri.krausAction {I A B : Type} [Fintype I] [Fintype A]
    (K : I → Matrix B A ℂ) (T : Matrix A A ℂ) : Matrix B B ℂ :=
  ∑ i : I, K i * T * (K i)ᴴ

noncomputable def Burri.Data.petzKraus {B : Type} [Fintype B] [DecidableEq B]
    (d : Burri.Data B) (e : Burri.E B) : Matrix Burri.A B ℂ :=
  let Q := Burri.krausAction d.noiseKraus d.rho
  cfc Real.sqrt d.rho * (d.noiseKraus e)ᴴ * cfc (fun x : ℝ => (Real.sqrt x)⁻¹) Q

noncomputable def Burri.Data.swKraus {B : Type} [Fintype B] (d : Burri.Data B)
    (U : Matrix (Burri.P B) (Burri.P B) ℂ) (e : Burri.E B) : Matrix Burri.A B ℂ :=
  ((U * d.W) * d.prepare).submatrix (fun k => (k, e)) id

-- These coordinates use the Schmidt basis and a full environment eigenbasis.
-- A full-rank qubit state makes the reference dimension two.
structure Burri.Data.Valid {B : Type} [Fintype B] [DecidableEq B]
    (d : Burri.Data B) : Prop where
  rho_positive : d.rho.PosSemidef
  rho_trace : Matrix.trace d.rho = 1
  rho_diagonal : ∀ i j, i ≠ j → d.rho i j = 0
  rho_full_rank : ∀ i, 0 < (d.rho i i).re
  reference_marginal : (fun i j => ∑ r : Burri.A, Burri.pure d.rho (r, i) (r, j)) = d.rho
  physical_isometry : d.isometryᴴ * d.isometry = 1
  environment_diagonal : ∀ e f, e ≠ f → d.environment e f = 0
  ancilla : ∃ a : Burri.A → Burri.A → ℂ,
    (∑ r : Burri.A, ∑ i : Burri.A, star (a r i) * a r i) = 1 ∧
    ∀ p b, d.prepare p b = if p.2.2 = b then a p.1 p.2.1 else 0
  W_unitary : d.Wᴴ * d.W = 1 ∧ d.W * d.Wᴴ = 1
  purification_identity : d.amplitude * (d.W * d.prepare).transpose = CFC.sqrt d.complement
  source_svd : ∃ H T : Matrix.unitaryGroup (Burri.P B) ℂ, ∃ s : Burri.P B → ℝ,
    (∀ i, 0 ≤ s i) ∧
    d.sourceMatrix = (H : Matrix (Burri.P B) (Burri.P B) ℂ) *
      Matrix.diagonal (fun i => (s i : ℂ)) * T
  output_full_rank : (Burri.krausAction d.noiseKraus d.rho).PosDef

def Burri.comparisonWitness (B : Type) [Fintype B] [DecidableEq B] (swBetter : Bool) : Prop :=
  ∃ (d : Burri.Data B) (noise : Burri.Channel Burri.A B) (petz : Burri.Channel B Burri.A),
    d.Valid ∧
    (∀ T, noise.action T = Burri.krausAction d.noiseKraus T) ∧
    (∀ T, petz.action T = Burri.krausAction d.petzKraus T) ∧
    ∀ U : Matrix (Burri.P B) (Burri.P B) ℂ, U * Uᴴ = 1 →
      (d.sourceMatrix * U).PosSemidef →
      ∃ sw : Burri.Channel B Burri.A,
        (∀ T, sw.action T = Burri.krausAction (d.swKraus U) T) ∧
        let Fsw := Burri.fidelity d.rho (fun T => sw.action (noise.action T))
        let Fpetz := Burri.fidelity d.rho (fun T => petz.action (noise.action T))
        if swBetter then Fpetz < Fsw else Fsw < Fpetz

-- One physical instance in each strict direction rules out both uniform orderings.
def wishpool_target_prop : Prop :=
  Burri.comparisonWitness (Fin 1) true ∧ Burri.comparisonWitness (Fin 2 × Fin 3) false

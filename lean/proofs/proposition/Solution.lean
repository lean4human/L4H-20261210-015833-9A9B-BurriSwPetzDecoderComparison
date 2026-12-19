-- trureturing-ref: 15bf71f93a0058651143c8fba8900e492c98cdc0
import Target
import D5.S3.Quantum.Recovery.BurriDecoderComparison

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder Kronecker
open Matrix
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Recovery
open D5.S3.Quantum.Information.PartialTraceMutualInformation

private noncomputable def BurriProof.wrap {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (channel : QuantumChannel A B) : Burri.Channel A B :=
  ⟨channel.toCompletelyPositiveMap, channel.trace_preserving⟩

private theorem BurriProof.fidelity {B : Type} [Fintype B] [DecidableEq B]
    (rho : Matrix Burri.A Burri.A ℂ) (noise : QuantumChannel Burri.A B)
    (decoder : QuantumChannel B Burri.A) :
    Burri.fidelity rho (fun T => (BurriProof.wrap decoder).action ((BurriProof.wrap noise).action T)) =
      CanonicalEntanglementFidelity.fidelity rho (decoder.comp noise) := by
  first
  | rfl
  | simp only [Burri.fidelity, Burri.Channel.action, BurriProof.wrap,
      CanonicalEntanglementFidelity.fidelity, CanonicalEntanglementFidelity.referenceExtension,
      QuantumChannel.comp_apply, Equiv.apply_symm_apply] <;> rfl

private noncomputable def BurriProof.forwardData : Burri.Data BurriReplacementDecoder.B :=
  ⟨BurriReplacementDecoder.rho, BurriReplacementDecoder.V, BurriReplacementDecoder.prepare,
    BurriReplacementDecoder.W⟩

private theorem BurriProof.forward_amplitude :
    BurriProof.forwardData.amplitude =
      (fun p b => BurriReplacementDecoder.sigmaVector p.1 b p.2) := by
  funext p b
  change (∑ i : Burri.A,
    CanonicalEntanglementFidelity.vector BurriReplacementDecoder.rho (p.1, i) *
      BurriReplacementDecoder.V (b, p.2) i) =
    BurriReplacementDecoder.sigmaVector p.1 b p.2
  rw [BurriDecoderComparison.forward_vector] <;> rfl

private theorem BurriProof.forward_complement :
    BurriProof.forwardData.complement = BurriReplacementDecoder.X := by
  ext p q
  have h := congrFun (congrFun BurriReplacementDecoder.physical_marginals.1 p) q
  change (∑ b : BurriReplacementDecoder.B, BurriProof.forwardData.amplitude p b *
    star (BurriProof.forwardData.amplitude q b)) = BurriReplacementDecoder.X p q
  rw [BurriProof.forward_amplitude]
  simpa only [BurriReplacementDecoder.physicalState, Matrix.vecMulVec_apply, Pi.star_apply]
    using h

private theorem BurriProof.forward_environment :
    BurriProof.forwardData.environment = BurriReplacementDecoder.sigmaE := by
  have hm := BurriReplacementDecoder.physical_marginals
  change partialTraceLeft BurriProof.forwardData.complement = BurriReplacementDecoder.sigmaE
  rw [BurriProof.forward_complement, ← hm.1] <;> exact hm.2.2

private theorem BurriProof.forward_root :
    CFC.sqrt BurriReplacementDecoder.X = BurriReplacementDecoder.X := by
  have hp := Matrix.posSemidef_vecMulVec_self_star BurriReplacementDecoder.psi
  have hs : BurriReplacementDecoder.X * BurriReplacementDecoder.X =
      BurriReplacementDecoder.X := by
    simp only [BurriReplacementDecoder.X, Matrix.vecMulVec_mul_vecMulVec,
      show (star BurriReplacementDecoder.psi) ⬝ᵥ BurriReplacementDecoder.psi = (1 : ℂ) from
        BurriReplacementDecoder.psi_normalized, one_smul]
  exact CFC.sqrt_unique hs hp.nonneg

private theorem BurriProof.forward_matrix :
    BurriProof.forwardData.sourceMatrix = BurriReplacementDecoder.M := by
  change (CFC.sqrt (Matrix.kronecker BurriReplacementDecoder.rho BurriProof.forwardData.environment) *
    CFC.sqrt BurriProof.forwardData.complement).transpose = _
  rw [BurriProof.forward_environment, BurriProof.forward_complement,
    BurriReplacementDecoder.product_marginal_root, BurriProof.forward_root] <;> rfl

private theorem BurriProof.forward_valid
    (href : partialTraceLeft (CanonicalEntanglementFidelity.pure BurriReplacementDecoder.rho) =
      BurriReplacementDecoder.rho) : BurriProof.forwardData.Valid := by
  refine ⟨BurriReplacementDecoder.rho_positive, BurriReplacementDecoder.rho_trace, ?_, ?_, href,
    BurriReplacementDecoder.source_isometry, ?_, ?_, ?_, ?_, ?_,
    BurriReplacementDecoder.petz_output_full_rank⟩
  · intro i j hij
    change BurriReplacementDecoder.rho i j = 0
    simp [BurriReplacementDecoder.rho, Matrix.diagonal_apply, hij]
  · intro i
    change 0 < (BurriReplacementDecoder.rho i i).re
    fin_cases i <;>
      norm_num [BurriReplacementDecoder.rho, Matrix.diagonal_apply, Complex.div_re]
  · intro e f hef
    rw [BurriProof.forward_environment]
    simp [BurriReplacementDecoder.sigmaE, Matrix.diagonal_apply, hef]
  · refine ⟨fun r i => BurriReplacementDecoder.psi (r, (i, 0)), ?_, ?_⟩
    · have hnorm : (∑ p : BurriReplacementDecoder.P,
          star (BurriReplacementDecoder.psi p) * BurriReplacementDecoder.psi p) = 1 :=
        BurriReplacementDecoder.psi_normalized
      simpa only [Fintype.sum_prod_type, Fin.sum_univ_one] using hnorm
    · rintro ⟨r, i, b'⟩ b
      have hb : b = 0 := Subsingleton.elim _ _
      have hb' : b' = 0 := Subsingleton.elim _ _
      subst b
      subst b'
      rfl
  · simp [BurriProof.forwardData, BurriReplacementDecoder.W]
  · rw [BurriProof.forward_complement, BurriProof.forward_root]
    change BurriProof.forwardData.amplitude *
      (BurriReplacementDecoder.W * BurriReplacementDecoder.prepare).transpose =
        BurriReplacementDecoder.X
    rw [BurriProof.forward_amplitude, BurriReplacementDecoder.W, Matrix.one_mul]
    funext p q
    have h := BurriReplacementDecoder.source_purification_identity p.1 p.2 q
    rw [BurriReplacementDecoder.source_square_root] at h
    change BurriReplacementDecoder.X p q = (BurriReplacementDecoder.W *ᵥ
      (fun z => BurriReplacementDecoder.sigmaVector p.1 0 p.2 *
        BurriReplacementDecoder.psi z)) q at h
    rw [BurriReplacementDecoder.W, Matrix.one_mulVec] at h
    change (∑ b : BurriReplacementDecoder.B, BurriReplacementDecoder.sigmaVector p.1 b p.2 *
      BurriReplacementDecoder.psi q) = BurriReplacementDecoder.X p q
    rw [Fin.sum_univ_one]
    exact h.symm
  · rw [BurriProof.forward_matrix]
    obtain ⟨H, T, s, hs, hm, _⟩ := BurriReplacementDecoder.source_svd
    exact ⟨H, T, s, hs, hm⟩

private noncomputable def BurriProof.reverseData : Burri.Data BurriReverseDecoder.B :=
  ⟨BurriReverseDecoder.rho, BurriReverseDecoder.V, BurriReverseDecoder.prepare,
    BurriReverseDecoder.W⟩

private theorem BurriProof.reverse_amplitude :
    BurriProof.reverseData.amplitude = BurriReverseSource.purifiedAmplitude := by
  have hv (r i : Burri.A) : Burri.vector BurriReverseDecoder.rho (r, i) =
      cfc Real.sqrt BurriReverseDecoder.rho r i := by
    by_cases h : r = i <;>
      simp [Burri.vector, BurriReversePetz.reference_root, Matrix.smul_apply,
        Matrix.one_apply, h, Ne.symm]
  funext p b
  simpa only [Burri.Data.amplitude, BurriProof.reverseData, hv]
    using (BurriReverseCompletion.physical_reference_amplitude p b).symm

private theorem BurriProof.reverse_complement :
    BurriProof.reverseData.complement = BurriReverseSource.X := by
  unfold Burri.Data.complement
  rw [BurriProof.reverse_amplitude]
  rfl

private theorem BurriProof.reverse_environment :
    BurriProof.reverseData.environment = BurriReverseSource.sigmaE := by
  change partialTraceLeft BurriProof.reverseData.complement = BurriReverseSource.sigmaE
  rw [BurriProof.reverse_complement]
  exact BurriReverseSource.physical_marginals.2

private theorem BurriProof.reverse_matrix :
    BurriProof.reverseData.sourceMatrix = BurriReverseSource.M := by
  change (CFC.sqrt (Matrix.kronecker BurriReverseDecoder.rho BurriProof.reverseData.environment) *
    CFC.sqrt BurriProof.reverseData.complement).transpose = _
  rw [BurriProof.reverse_environment, BurriProof.reverse_complement] <;> rfl

private theorem BurriProof.reverse_valid
    (href : partialTraceLeft (CanonicalEntanglementFidelity.pure BurriReverseDecoder.rho) =
      BurriReverseDecoder.rho) : BurriProof.reverseData.Valid := by
  refine ⟨BurriReversePetz.reference_positive, BurriReversePetz.reference_trace, ?_, ?_, href,
    BurriReverseCompletion.physical_isometry, ?_, ?_,
    BurriReverseCompletion.source_permutation_unitary, ?_, ?_, ?_⟩
  · intro i j hij
    change BurriReverseDecoder.rho i j = 0
    simp [BurriReverseDecoder.rho, Matrix.smul_apply, Matrix.one_apply, hij]
  · intro i
    change 0 < (BurriReverseDecoder.rho i i).re
    norm_num [BurriReverseDecoder.rho, Matrix.smul_apply, Matrix.one_apply, Complex.div_re]
  · intro e f hef
    rw [BurriProof.reverse_environment]
    simp [BurriReverseSource.sigmaE, Matrix.diagonal_apply, hef]
  · exact ⟨BurriReverseDecoder.ancilla, BurriReverseCompletion.ancilla_normalized, fun _ _ => rfl⟩
  · change BurriProof.reverseData.amplitude *
      (BurriReverseDecoder.W * BurriReverseDecoder.prepare).transpose =
        CFC.sqrt BurriProof.reverseData.complement
    rw [BurriProof.reverse_amplitude, BurriProof.reverse_complement]
    exact BurriReverseCompletion.source_purification_identity
  · rw [BurriProof.reverse_matrix]
    obtain ⟨H, T, s, hs, hm, _⟩ := BurriReverseCompletion.full_source_svd
    exact ⟨H, T, s, hs, hm⟩
  · change (∑ e : BurriReverseDecoder.E, BurriReverseDecoder.noiseKraus e *
        BurriReverseDecoder.rho * (BurriReverseDecoder.noiseKraus e)ᴴ).PosDef
    rw [BurriReverseDecoder.noise_output]
    exact BurriReversePetz.output_positive

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨hrefF, hrefR, _, _, _, hforward, hreverse⟩ := BurriDecoderComparison.result
  constructor
  · refine ⟨BurriProof.forwardData, BurriProof.wrap BurriReplacementDecoder.noiseChannel,
      BurriProof.wrap BurriReplacementDecoder.petzChannel, BurriProof.forward_valid hrefF.2.2,
      ?_, ?_, ?_⟩
    · exact (finite_kraus_quantum_channel BurriReplacementDecoder.noiseKraus
        BurriReplacementDecoder.noise_normalization).choose_spec
    · intro T
      have hk : BurriProof.forwardData.petzKraus = BurriReplacementDecoder.petzKraus :=
        funext fun e => (BurriReplacementDecoder.petz_kraus_identification e).symm
      change _ = Burri.krausAction BurriProof.forwardData.petzKraus T
      rw [hk]
      exact BurriReplacementDecoder.ordinary_petz_channel.choose_spec T
    · intro U hu hp
      rw [BurriProof.forward_matrix] at hp
      obtain ⟨decoder, haction, hlt⟩ := hforward U hu hp
      refine ⟨BurriProof.wrap decoder, haction, ?_⟩
      change Burri.fidelity BurriReplacementDecoder.rho _ < Burri.fidelity BurriReplacementDecoder.rho _
      simpa only [BurriProof.fidelity] using hlt
  · refine ⟨BurriProof.reverseData, BurriProof.wrap BurriReverseFidelity.noiseChannel,
      BurriProof.wrap BurriReversePetz.petzChannel, BurriProof.reverse_valid hrefR.2.2,
      ?_, ?_, ?_⟩
    · exact BurriReverseDecoder.physical_channel.choose_spec
    · intro T
      have hk : BurriProof.reverseData.petzKraus = BurriReverseDecoder.slice := by
        funext e
        change cfc Real.sqrt BurriReverseDecoder.rho * (BurriReverseDecoder.noiseKraus e)ᴴ *
          SpectralTransposeRecovery.spectralInverseSqrt
            (∑ f : BurriReverseDecoder.E, BurriReverseDecoder.noiseKraus f *
              BurriReverseDecoder.rho * (BurriReverseDecoder.noiseKraus f)ᴴ) = _
        rw [BurriReverseDecoder.noise_output]
        exact BurriReversePetz.petz_kraus_identification e
      change _ = Burri.krausAction BurriProof.reverseData.petzKraus T
      rw [hk]
      exact BurriReversePetz.petz_channel_action T
    · intro U hu hp
      rw [BurriProof.reverse_matrix] at hp
      obtain ⟨decoder, haction, hlt⟩ := hreverse U hu hp
      refine ⟨BurriProof.wrap decoder, haction, ?_⟩
      change Burri.fidelity BurriReverseDecoder.rho _ < Burri.fidelity BurriReverseDecoder.rho _
      simpa only [BurriProof.fidelity] using hlt

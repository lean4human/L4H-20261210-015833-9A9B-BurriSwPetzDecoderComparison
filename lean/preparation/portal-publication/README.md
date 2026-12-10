# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schumacher–Westmoreland versus Petz decoding in one-shot entanglement transmission

## Original statement

    For finite-dimensional one-shot entanglement transmission, Burri's Question 1 asks which performs better, the Schumacher–Westmoreland (SW) decoder or the ordinary Petz decoder. Performance on an input density operator $\rho_A$ and a noise channel $\mathcal N_{A\to B}$ is the entanglement fidelity $F_e(\rho_A,\mathcal D_{B\to A}\circ\mathcal N_{A\to B})$.
    
    Show that neither decoder uniformly dominates the other. Exhibit one physical instance with
    $$
    F_e(\rho_A,\mathcal D^{\mathrm P}_{B\to A}\circ\mathcal N_{A\to B})
    <
    F_e(\rho_A,\mathcal D^{\mathrm{SW}}_{B\to A}\circ\mathcal N_{A\to B})
    $$
    and another with the reverse strict inequality. In each instance the inequality must hold for every admissible unitary polar completion in the chosen Appendix A construction.

## Source or original work

    Laura Burri, Entanglement fidelity of Petz decoder for one-shot entanglement transmission, arXiv:2502.17411v1, 24 February 2025. §3 C, Question 1, printed and PDF p. 8. See the three numerical settings on pp. 8–9 and the unrestricted question in §4, p. 10.

## Definitions and assumptions

    The domain in the paper is all finite-dimensional density operators $\rho_A$ and completely positive, trace-preserving noise channels $\mathcal N_{A\to B}$. The Lean target asks for two witnesses with full-rank qubit input states and output dimensions one and six. The two witnesses may use different input states and channels.
    
    In each witness, use a Stinespring isometry $V\colon A\to B\otimes E$ with the full environment $E\simeq A\otimes B$. Work in the Schmidt basis of the reference and an eigenbasis of the environment marginal. Write $\sigma_{RE}$ for the complementary marginal of the purified output, and $\sigma_R$ and $\sigma_E$ for its marginals. Appendix A uses
    $$
    M=\left((\sigma_R\otimes\sigma_E)^{1/2}\sigma_{RE}^{1/2}\right)^{\mathsf T}.
    $$
    With the fixed unit ancilla and the unitary $W$ satisfying (A.9), use (A.10)–(A.13) for the physical SW channel. The unitary $U$ ranges over all complex matrices satisfying $UU^\dagger=I$ and $MU\succeq 0$. The witness includes a singular value decomposition of $M$ with nonnegative singular values.
    
    The ordinary Petz channel is the map from Definition 3 and (2.11) at $\rho_A$. The witnesses have full-rank $\mathcal N(\rho_A)$. The target computes both fidelities as the squared fidelity in (2.8), equivalently the pure-state overlap in (2.9), using the same positive-square-root purification within each instance.

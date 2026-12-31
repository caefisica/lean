# lean

[Lean 4](https://lean-lang.org/) proofs of results from the
[caefisica physics notes](https://web.caefisica.workers.dev/apuntes/), built on
[Mathlib](https://github.com/leanprover-community/mathlib4).

Lean confirms that a result follows from its assumptions. It does not tell you
whether a model describes a real material.

## Solid state

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [CrystalRotation](Caefisica/SolidState/CrystalRotation.lean) | A rotation that preserves a lattice is by 60°, 90°, 120°, 180° or 360° | [Simetría](https://web.caefisica.workers.dev/apuntes/estado-sólido/7-simetría/) |
| [ReciprocalLattice](Caefisica/SolidState/ReciprocalLattice.lean) | The reciprocal vectors satisfy aᵢ · bⱼ = 2π δᵢⱼ | [Cristales](https://web.caefisica.workers.dev/apuntes/estado-sólido/2-cristales/) |
| [Diffraction](Caefisica/SolidState/Diffraction.lean) | A wave is diffracted by G exactly when 2 k · G = G² | [Cristales](https://web.caefisica.workers.dev/apuntes/estado-sólido/2-cristales/) |
| [BlochTheorem](Caefisica/SolidState/BlochTheorem.lean) | In a one-dimensional periodic potential, every allowed energy has a state that is a plane wave times a periodic function | [Bandas de energía](https://web.caefisica.workers.dev/apuntes/estado-sólido/3-bandas-de-energía/) |
| [TightBindingChain](Caefisica/SolidState/TightBindingChain.lean) | Bloch waves are eigenstates of the chain, and the band is 4B wide | [Bandas de energía](https://web.caefisica.workers.dev/apuntes/estado-sólido/3-bandas-de-energía/) |
| [LennardJones](Caefisica/SolidState/LennardJones.lean) | The potential has a single minimum, at 2^(1/6) σ | [Enlace químico](https://web.caefisica.workers.dev/apuntes/estado-sólido/6-enlace-químico/) |

## Optics

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [BrewsterAngle](Caefisica/Optics/BrewsterAngle.lean) | Light polarized in the plane of incidence is not reflected exactly when the reflected and refracted rays are perpendicular, and then tan θ = n₂/n₁ | [Polarización](https://web.caefisica.workers.dev/apuntes/óptica/3-polarización/) |
| [DiffractionGrating](Caefisica/Optics/DiffractionGrating.lean) | N slits give the pattern sin(Nδ/2) / sin(δ/2), with its principal maxima exactly where d sin θ = mλ | [Difracción](https://web.caefisica.workers.dev/apuntes/óptica/5-difracción/) |

## Nuclear physics

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [DecayChain](Caefisica/NuclearPhysics/DecayChain.lean) | The formula for the daughters of a radioactive parent is the only solution, and gives the transient equilibrium | [Radiactividad](https://web.caefisica.workers.dev/apuntes/física-nuclear/4-radiactividad/) |
| [PairProduction](Caefisica/NuclearPhysics/PairProduction.lean) | A photon cannot become an electron and a positron in empty space | [Radiación y materia](https://web.caefisica.workers.dev/apuntes/física-nuclear/6-radiación-y-materia/) |

## Analytical mechanics

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [CentralForce](Caefisica/AnalyticalMechanics/CentralForce.lean) | Under a central force, angular momentum is conserved and the motion stays in a plane | [Fuerzas centrales](https://web.caefisica.workers.dev/apuntes/mecánica-analítica/7-fuerzas-centrales/) |
| [LorentzTransformation](Caefisica/AnalyticalMechanics/LorentzTransformation.lean) | A linear change of coordinates that preserves the interval, and reverses neither axis, is a Lorentz transformation. Speeds below c add up to a speed below c | [Relatividad especial](https://web.caefisica.workers.dev/apuntes/mecánica-analítica/10-relatividad-especial/) |

## Classical mechanics

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [NoetherTheorem](Caefisica/ClassicalMechanics/NoetherTheorem.lean) | A symmetry of the Lagrangian gives a conserved quantity. Among them are the energy, the momentum of a cyclic coordinate and the conserved quantity of the damped oscillator | [Principios variacionales](https://web.caefisica.workers.dev/apuntes/mecánica-clásica/2-principios-variacionales/) |
| [HamiltonEquations](Caefisica/ClassicalMechanics/HamiltonEquations.lean) | Lagrange's equations give Hamilton's equations, and H is conserved when it does not depend on time | [Ecuaciones de Hamilton](https://web.caefisica.workers.dev/apuntes/mecánica-clásica/3-ecuaciones-de-hamilton/) |

## Calculus

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [ZeroDerivative](Caefisica/Calculus/ZeroDerivative.lean) | A function with derivative zero is constant. The conservation laws use it | |
| [Curvature](Caefisica/Calculus/Curvature.lean) | The curvature of a curve is the length of r′ × r″ divided by the cube of the length of r′ | [Cálculo vectorial](https://web.caefisica.workers.dev/apuntes/cálculo/2-vectorial/) |
| [Gradient](Caefisica/Calculus/Gradient.lean) | The derivative of f in the direction u is ∇f · u. Where ∇f is not zero, the tangent plane of the surface f = 0 is the plane perpendicular to ∇f | [Cálculo vectorial](https://web.caefisica.workers.dev/apuntes/cálculo/2-vectorial/) |

## Mathematical physics

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [EquationType](Caefisica/MathematicalPhysics/EquationType.lean) | A change of coordinates does not change whether a second-order equation is hyperbolic, elliptic or parabolic, and characteristic coordinates give its canonical form | [Clasificación](https://web.caefisica.workers.dev/apuntes/física-matemática/2-clasificación/) |
| [MaximumPrinciple](Caefisica/MathematicalPhysics/MaximumPrinciple.lean) | In a bounded region, a harmonic function takes its largest and smallest values on the boundary, so Dirichlet's problem has at most one solution | [Funciones de Green](https://web.caefisica.workers.dev/apuntes/física-matemática/3-funciones-de-green/) |

## Statistical physics

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [GibbsDistribution](Caefisica/StatisticalPhysics/GibbsDistribution.lean) | The Gibbs distribution is the only minimum of the free energy | [Entropía y flujo de calor](https://web.caefisica.workers.dev/apuntes/física-estadística/8a-entropía/) |
| [MeanFieldMagnet](Caefisica/StatisticalPhysics/MeanFieldMagnet.lean) | Without a field, the mean-field equation has three solutions below the critical temperature, and only m = 0 from there up | [Ferromagnetismo y modelo de Ising](https://web.caefisica.workers.dev/apuntes/física-estadística/12-modelo-de-ising/) |
| [OscillatorQuanta](Caefisica/StatisticalPhysics/OscillatorQuanta.lean) | N oscillators share k quanta in (N + k − 1)! / (k! (N − 1)!) ways, which gives the distribution of the total energy in thermal equilibrium | [Ensembles](https://euf.caefisica.workers.dev/teoria/ensembles) |

## Thermodynamics

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [MaxwellRelations](Caefisica/Thermodynamics/MaxwellRelations.lean) | The differentials of U, F, H and G give the four Maxwell relations | [Potenciales termodinámicos](https://web.caefisica.workers.dev/apuntes/termodinámica/5-potenciales-termodinámicos/) |
| [ThirdLaw](Caefisica/Thermodynamics/ThirdLaw.lean) | If the heat capacity has a limit at absolute zero, that limit is zero. No finite number of cooling steps reaches absolute zero | [Tercera ley](https://web.caefisica.workers.dev/apuntes/termodinámica/6-tercera-ley/) |
| [PhaseEquilibrium](Caefisica/Thermodynamics/PhaseEquilibrium.lean) | The total entropy of two phases that exchange energy, volume and particles is stationary exactly when they share temperature, pressure and chemical potential. A maximum of the entropy therefore gives the three equalities | [Equilibrio de fases](https://web.caefisica.workers.dev/apuntes/termodinámica/7-equilibrio-de-fases/) |
| [HeatExchange](Caefisica/Thermodynamics/HeatExchange.lean) | Heat between a body and a reservoir, or between two equal bodies, always increases the total entropy. An engine between two equal bodies gives at most the work C(√T₁ − √T₂)² | [Entropía](https://euf.caefisica.workers.dev/teoria/entropia) |

## Quantum mechanics

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [CanonicalCommutation](Caefisica/QuantumMechanics/CanonicalCommutation.lean) | Momentum generates the translations, its components commute, and [xᵢ, pⱼ] = iħ δᵢⱼ | [Operadores de posición y de momento](https://web.caefisica.workers.dev/apuntes/cuántica/1-operadores-de-posición-y-momento/) |
| [PlaneWaves](Caefisica/QuantumMechanics/PlaneWaves.lean) | The states of definite momentum are the multiples of a plane wave, and no others | [Operadores de posición y de momento](https://web.caefisica.workers.dev/apuntes/cuántica/1-operadores-de-posición-y-momento/) |
| [InfiniteWell](Caefisica/QuantumMechanics/InfiniteWell.lean) | The mean square position in the even states of an infinite well, and the probability that a particle stays in the ground state when the well suddenly widens | [Potenciales en una dimensión](https://euf.caefisica.workers.dev/teoria/potenciales-1d) |
| [SpinHalf](Caefisica/QuantumMechanics/SpinHalf.lean) | A spin 1/2 measured along any axis gives only ±ħ/2, and an axis tilted by θ gives +ħ/2 with probability cos²(θ/2) | [Momento angular y espín](https://euf.caefisica.workers.dev/teoria/momento-angular) |
| [AngularMomentum](Caefisica/QuantumMechanics/AngularMomentum.lean) | The commutators alone give the ladder: J± moves the value of Jz by ±ħ, Jz commutes with J², and J∓J± = J² − Jz² ∓ ħJz | [Momento angular y espín](https://euf.caefisica.workers.dev/teoria/momento-angular) |

## Modern physics

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [ComptonScattering](Caefisica/ModernPhysics/ComptonScattering.lean) | A photon that hits an electron at rest conserves energy and momentum exactly when its wavelength grows by h/(mc) (1 − cos θ) | [Efecto Compton](https://web.caefisica.workers.dev/apuntes/física-moderna/4-efecto-compton/) |
| [WienDisplacement](Caefisica/ModernPhysics/WienDisplacement.lean) | Planck's distribution has a single maximum, at λT = hc/(xk), where x is the only positive solution of 5(1 − e⁻ˣ) = x | [Radiación de cuerpo negro](https://web.caefisica.workers.dev/apuntes/física-moderna/2-cuerpo-negro/) |

## General relativity

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [CircularOrbits](Caefisica/GeneralRelativity/CircularOrbits.lean) | Around a black hole, light has a single circular orbit, at 3GM. A massive particle has none, one or two, and the stable ones lie beyond 6GM | [Geodésicas](https://web.caefisica.workers.dev/apuntes/relatividad-general/3-geodésicas/) |

## Electromagnetism

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [LeviCivita](Caefisica/Electromagnetism/LeviCivita.lean) | The products of two Levi-Civita tensors, and the triple cross product A × (B × C) = B(A · C) − C(A · B) | [Notación indicial y campos vectoriales](https://web.caefisica.workers.dev/apuntes/electromagnetismo/1-análisis-vectorial/) |

## Seismology

| File | Result | Notes (in Spanish) |
| --- | --- | --- |
| [WaveReflection](Caefisica/Seismology/WaveReflection.lean) | The continuity conditions fix the reflected and transmitted amplitudes, and the energy is conserved. Beyond the critical angle all of it is reflected | [Ondas en una cuerda](https://web.caefisica.workers.dev/apuntes/sismología/1-ondas-en-una-cuerda/) |
| [PrincipalStress](Caefisica/Seismology/PrincipalStress.lean) | A symmetric stress has three perpendicular principal axes, and no plane has more shear than half the difference of the extreme stresses | [Esfuerzo y deformación](https://web.caefisica.workers.dev/apuntes/sismología/2-esfuerzo-y-deformación/) |
| [BodyWaves](Caefisica/Seismology/BodyWaves.lean) | The only plane waves of an isotropic solid are the P wave and the S wave | [Ondas P y S](https://web.caefisica.workers.dev/apuntes/sismología/3-ondas-p-y-s/) |
| [SnellLaw](Caefisica/Seismology/SnellLaw.lean) | A path across a contact is the fastest exactly when it satisfies Snell's law | [Ondas en una interfaz](https://web.caefisica.workers.dev/apuntes/sismología/4-ondas-en-una-interfaz/) |
| [RayleighWave](Caefisica/Seismology/RayleighWave.lean) | In a Poisson solid the Rayleigh wave has a single speed, √(2 − 2/√3) β | [Ondas superficiales y dispersión](https://web.caefisica.workers.dev/apuntes/sismología/5-ondas-superficiales/) |
| [HeadWave](Caefisica/Seismology/HeadWave.lean) | The travel time of the head wave, and the distance from which it arrives before the direct wave | [Refracción y reflexión sísmica](https://web.caefisica.workers.dev/apuntes/sismología/7-refracción-y-reflexión/) |
| [DoubleCouple](Caefisica/Seismology/DoubleCouple.lean) | The moment tensor of a fault has the axes n + d, n − d and n × d, with values M₀, −M₀ and 0 | [Mecanismos focales y tensor de momento](https://web.caefisica.workers.dev/apuntes/sismología/11-mecanismos-focales/) |

## Check the proofs

You need [mise](https://mise.jdx.dev/) and about 7 GB of free space.

```sh
mise install
mise run install   # downloads the parts of Mathlib that the proofs import
mise run check
```

To step through a proof, open the folder in VS Code with the
[Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4).

## Add a proof

1. Pick a result from the notes, or from the theory sheets of the
   [exam practice site](https://euf.caefisica.workers.dev), that follows
   mathematically from its assumptions. A measurement or a numerical estimate
   does not qualify.
2. Create `Caefisica/<Subject>/<Result>.lean`, named after the result.
   `mise run check` picks it up.
3. Import only the Mathlib modules that the proof needs, never all of `Mathlib`,
   which takes 5 GB more. Then run `mise run install` again to download them.
   `#min_imports in` before a theorem suggests which ones.
4. Follow Mathlib's [naming](https://leanprover-community.github.io/contribute/naming.html)
   and [style](https://leanprover-community.github.io/contribute/style.html)
   guides, and use the subject as the namespace. Start the file with what it
   proves.
5. Add a row to the subject's table above.

[Physlib](https://github.com/leanprover-community/physlib) is a larger project
that covers more areas of physics.

# lean

Demostraciones de resultados de los
[apuntes de caefisica](https://web.caefisica.workers.dev/apuntes/), escritas en
[Lean 4](https://lean-lang.org/) con
[Mathlib](https://github.com/leanprover-community/mathlib4). Lean revisa cada
paso y rechaza una demostración incompleta.

Lean confirma que la conclusión sale de las hipótesis. No dice si el modelo
describe bien un material.

## Estado sólido

| Archivo | Qué demuestra | Apuntes |
| --- | --- | --- |
| [Simetria.lean](Caefisica/EstadoSolido/Simetria.lean) | Un giro que conserva una red solo puede ser de 60°, 90°, 120°, 180° o 360° | [Simetría](https://web.caefisica.workers.dev/apuntes/estado-sólido/7-simetría/) |
| [Cristales.lean](Caefisica/EstadoSolido/Cristales.lean) | Los vectores de la red recíproca cumplen aᵢ · bⱼ = 2π δᵢⱼ | [Cristales](https://web.caefisica.workers.dev/apuntes/estado-sólido/2-cristales/) |
| [Bandas.lean](Caefisica/EstadoSolido/Bandas.lean) | Las ondas de Bloch son estados propios de la cadena de enlace fuerte, y la banda mide 4B | [Bandas de energía](https://web.caefisica.workers.dev/apuntes/estado-sólido/3-bandas-de-energía/) |
| [Enlace.lean](Caefisica/EstadoSolido/Enlace.lean) | El potencial de Lennard-Jones tiene un solo mínimo, en 2^(1/6) σ | [Enlace químico](https://web.caefisica.workers.dev/apuntes/estado-sólido/6-enlace-químico/) |

## Revisar las demostraciones

Necesitas [mise](https://mise.jdx.dev/) y unos 11 GB libres.

```sh
mise install
mise run setup   # descarga Mathlib ya compilado
mise run check
```

Para leer una demostración paso a paso, abre la carpeta en VS Code con la
extensión [Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4).

## Añadir una demostración

1. Elige un resultado de los apuntes que sea una consecuencia matemática de sus
   hipótesis. Una medida o una aproximación numérica no sirve.
2. Crea el archivo en la carpeta de su curso. `mise run check` lo incluye solo.
3. Escribe al inicio qué demuestra y a qué ecuación de los apuntes corresponde.
4. Añade una fila a la tabla de arriba.

[Physlib](https://github.com/leanprover-community/physlib) es un proyecto mayor,
en inglés, con más áreas de la física.

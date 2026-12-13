$ErrorActionPreference = "Stop"
python verify_lean.py
if ($LASTEXITCODE -ne 0) { throw "Lean verification failed" }
python audit.py
if ($LASTEXITCODE -ne 0) { throw "Independent replay failed" }
xelatex -interaction=nonstopmode -halt-on-error A355008.tex
if ($LASTEXITCODE -ne 0) { throw "First XeLaTeX pass failed" }
xelatex -interaction=nonstopmode -halt-on-error A355008.tex
if ($LASTEXITCODE -ne 0) { throw "Second XeLaTeX pass failed" }

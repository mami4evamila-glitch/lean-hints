# Образ з усім потрібним: Python 3 + Lean 4 (через elan) + зібраний проєкт.
# Збірка:  docker build -t lean-hints .
# Запуск:  docker run --rm -p 8765:8765 lean-hints   →  http://localhost:8765
FROM python:3.12-slim

RUN apt-get update \
 && apt-get install -y --no-install-recommends curl ca-certificates git \
 && rm -rf /var/lib/apt/lists/*

# elan; версію Lean бере з lean/lean-toolchain
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
ENV PATH="/root/.elan/bin:${PATH}"

WORKDIR /app
COPY lean/ lean/
RUN cd lean && lake build

COPY service/ service/
COPY web/ web/
COPY tests/ tests/
COPY experiment/ experiment/

ENV HOST=0.0.0.0 PORT=8765
EXPOSE 8765
CMD ["python3", "service/server.py"]

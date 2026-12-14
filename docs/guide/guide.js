// The examples illustrate recorded results. The budget uses AdmissionC.elementsCheck.
const buttons = document.querySelectorAll("button[data-switch]");
for (const button of buttons) {
  button.addEventListener("click", () => {
    for (const option of buttons) {
      if (option.dataset.switch !== button.dataset.switch) continue;
      const selected = option === button;
      option.setAttribute("aria-pressed", String(selected));
      document.getElementById(option.getAttribute("aria-controls")).hidden = !selected;
    }
  });
}

const cost = document.getElementById("cost");
if (cost) {
  const excess = document.getElementById("excess");
  const decision = document.getElementById("decision");

  function updateBudget() {
    const price = cost.valueAsNumber;
    const admitted = !excess.checked && price > 1000 && price <= 2000;
    document.getElementById("amount").textContent = price.toLocaleString("en-US");
    decision.className = admitted ? "detail good" : "detail warn";
    if (excess.checked) {
      decision.textContent = "Rejected. Memory exceeds 5,242,880 cells. The budget is never checked.";
    } else if (price > 2000) {
      decision.textContent = "Rejected. Cost exceeds 2,000 mWU.";
    } else if (price <= 1000) {
      decision.textContent = "Rejected. Cost must exceed 1,000 mWU.";
    } else {
      decision.textContent = "Admitted. Cost is above 1,000 mWU and at most 2,000 mWU. Execution can still fail.";
    }
  }

  cost.addEventListener("input", updateBudget);
  excess.addEventListener("change", updateBudget);
  for (const preset of document.querySelectorAll("[data-cost]")) {
    preset.addEventListener("click", () => {
      cost.value = preset.dataset.cost;
      updateBudget();
    });
  }
  updateBudget();
}

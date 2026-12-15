const menu = document.getElementById('menu')
menu.onclick = () =>
  menu.setAttribute(
    'aria-expanded',
    document.getElementById('navlinks').classList.toggle('open'),
  )
const groups = Array.from(document.querySelectorAll('[data-group]'))
for (const button of groups)
  button.onclick = () => {
    for (const b of groups) b.setAttribute('aria-pressed', b === button)
    for (const s of document.querySelectorAll('[data-section]'))
      s.hidden =
        button.dataset.group !== 'all' &&
        button.dataset.group !== s.dataset.section
  }
function focusNote() {
  const n = document.getElementById(location.hash.slice(1))
  if (n?.matches('details')) {
    if (n.parentNode.hidden) groups[0].click()
    n.open = true
    n.scrollIntoView()
  }
}
window.addEventListener('hashchange', focusNote)
focusNote()
